"""Design visualisation helpers backed by TLC (exact, deterministic).

* :func:`lifecycle` - the reachable state graph projected onto one *path
  expression* (``phase``, ``timer[c1]``, ``current[c1].hasResult``).  Evaluated
  in Python on the parsed state values, so only pure paths are accepted:

      path   ::= identifier { "[" key "]" | "." field }
      key    ::= integer | "string" | TRUE | FALSE | model-value identifier

* :func:`lifecycle_candidates` - expressions worth drawing (2..8 values that change).
* :func:`tour` - a shortest behavior in which every action happens.
* :func:`relabel_trace` - give a trace from the original spec precise action
  names (e.g. ``ReceiveConfig`` instead of ``Next``) by recomputing each step's
  successors with the flattened relation.

The state graph comes from :func:`tlaviz.tlc.state_graph` (precise labels) and
is cached per (spec, cfg, file contents, max_states), so several lifecycles
reuse one TLC run.
"""

from __future__ import annotations

import os
import re
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import tlc as _tlc
from .results import StateGraph, TLCResult, TraceState
from .review_types import Lifecycle, LifecycleEdge
from .tlc import TLCError
from .tlc_values import canonical_value, format_value, parse_value

__all__ = ["lifecycle", "lifecycle_candidates", "tour", "relabel_trace", "parse_path", "PathError"]

UNDEFINED = "(undefined)"


class PathError(ValueError):
    pass


# ---------------------------------------------------------------------------- path expressions

_PATH_TOKEN = re.compile(
    r"""\s*(?:
        (?P<ident>[A-Za-z_][A-Za-z0-9_]*)
      | (?P<str>"(?:[^"\\]|\\.)*")
      | (?P<int>-?\d+)
      | (?P<op>[\[\].])
    )""",
    re.VERBOSE,
)


def parse_path(expression: str) -> tuple[str, list[tuple[str, dict]]]:
    """Parse ``var{[key]|.field}`` into (variable, [("index", key value) | ("field", name)])."""
    toks: list[tuple[str, str]] = []
    pos = 0
    text = expression.strip()
    while pos < len(text):
        m = _PATH_TOKEN.match(text, pos)
        if not m or m.end() == pos:
            raise PathError(f"Unsupported expression {expression!r}: only paths like var, var[key], var.field are allowed.")
        pos = m.end()
        kind = m.lastgroup
        toks.append((kind, m.group(kind)))
    if not toks or toks[0][0] != "ident" or toks[0][1] in ("TRUE", "FALSE"):
        raise PathError(f"Unsupported expression {expression!r}: it must start with a variable name.")
    var = toks[0][1]
    steps: list[tuple[str, dict]] = []
    i = 1
    while i < len(toks):
        kind, val = toks[i]
        if (kind, val) == ("op", "."):
            if i + 1 >= len(toks) or toks[i + 1][0] != "ident":
                raise PathError(f"Unsupported expression {expression!r}: '.' must be followed by a field name.")
            steps.append(("field", {"t": "str", "v": toks[i + 1][1]}))
            i += 2
        elif (kind, val) == ("op", "["):
            if i + 2 >= len(toks) or toks[i + 2] != ("op", "]") or toks[i + 1][0] == "op":
                raise PathError(f"Unsupported expression {expression!r}: an index must be a single literal, e.g. [c1], [\"x\"], [3].")
            key = parse_value(toks[i + 1][1])
            if key["t"] == "raw":
                raise PathError(f"Unsupported index {toks[i + 1][1]!r} in {expression!r}.")
            steps.append(("index", key))
            i += 3
        else:
            raise PathError(f"Unsupported expression {expression!r}: unexpected {val!r}.")
    return var, steps


def _apply(value: dict, step: tuple[str, dict]) -> dict | None:
    kind, key = step
    t, v = value.get("t"), value.get("v")
    ck = canonical_value(key)
    if t == "record":
        name = key.get("v") if key.get("t") in ("str", "model") else None
        for f, x in v:
            if f == name:
                return x
        return None
    if t == "fn":
        for k, x in v:
            if canonical_value(k) == ck or (kind == "field" and k == {"t": "str", "v": key["v"]}):
                return x
        return None
    if t == "seq" and kind == "index" and key.get("t") == "int":
        n = key["v"]
        return v[n - 1] if 1 <= n <= len(v) else None
    return None


def _evaluate(values: dict, var: str, steps: list) -> str:
    """The formatted value of the path, or - where the path does not exist in this
    state - ``(<longest existing prefix> = <its value>)`` when that value is a
    scalar (e.g. ``(current[c1] = none)``), else ``(undefined)``."""
    cur = values.get(var)
    if cur is None:
        return UNDEFINED
    text = var
    for kind, key in steps:
        nxt = _apply(cur, (kind, key))
        if nxt is None:
            if cur.get("t") in ("model", "str", "int", "bool"):
                return f"({text} = {format_value(cur)})"
            return UNDEFINED
        cur = nxt
        text += f".{key['v']}" if kind == "field" else f"[{format_value(key)}]"
    return format_value(canonical_value(cur))


# ---------------------------------------------------------------------------- cached graph

_GRAPH_CACHE: dict[tuple, StateGraph] = {}
_GRAPH_LOCK = threading.Lock()


def _graph(spec_path: str, cfg_path: str | None, max_states: int, timeout: float | None) -> StateGraph:
    spec, cfg = _tlc._require_cfg(spec_path, cfg_path)
    key = (spec, cfg, _tlc._read_text(cfg), _tlc._dir_signature(spec), max_states)
    with _GRAPH_LOCK:
        if key in _GRAPH_CACHE:
            return _GRAPH_CACHE[key]
    g = _tlc.state_graph(spec, cfg, max_states=max_states, timeout=timeout)
    if g.result is not None and g.result.status in ("ok",):
        with _GRAPH_LOCK:
            if len(_GRAPH_CACHE) > 8:
                _GRAPH_CACHE.clear()
            _GRAPH_CACHE[key] = g
    return g


# ---------------------------------------------------------------------------- lifecycle


def lifecycle(
    spec_path: str, cfg_path: str | None, expression: str, *, max_states: int = 200_000, timeout: float | None = 120
) -> Lifecycle:
    """Exact projection of the reachable state graph onto ``expression``.

    Every reachable state contributes its value of ``expression`` (a node); every
    transition u -> v contributes an edge proj(u) -> proj(v) labelled with its
    action.  Self-loops (steps that do not change the value) are kept; they have
    ``source == target``.  ``complete`` is False when the state graph was
    truncated at ``max_states`` (or TLC did not finish) - then the picture may
    miss values and transitions.  Raises :class:`PathError` for expressions that
    are not pure paths and :class:`~tlaviz.tlc.TLCError` when TLC fails."""
    var, steps = parse_path(expression)
    g = _graph(spec_path, cfg_path, max_states, timeout)
    if g.result is not None and g.result.status not in ("ok",) and not g.nodes:
        raise TLCError(f"Could not explore the model: {g.result.summary}", g.result)
    if g.nodes and var not in g.nodes[0].values:
        raise PathError(f"{var} is not a variable of this model (variables: {', '.join(sorted(g.nodes[0].values))}).")
    return _project(g, expression, var, steps)


def _project(g: StateGraph, expression: str, var: str, steps: list) -> Lifecycle:
    proj: dict[str, str] = {}
    nodes: list[str] = []
    initial: list[str] = []
    for n in g.nodes:
        p = _evaluate(n.values, var, steps)
        proj[n.id] = p
        if p not in nodes:
            nodes.append(p)
        if n.initial and p not in initial:
            initial.append(p)
    edges: dict[tuple[str, str], LifecycleEdge] = {}
    for e in g.edges:
        if e.source not in proj or e.target not in proj:
            continue
        key = (proj[e.source], proj[e.target])
        le = edges.get(key)
        if le is None:
            le = edges[key] = LifecycleEdge(source=key[0], target=key[1], actions=[], count=0)
        le.count += 1
        if e.action is not None and e.action not in le.actions:
            le.actions.append(e.action)
    for le in edges.values():
        le.actions.sort()
    order = {v: i for i, v in enumerate(nodes)}
    return Lifecycle(
        expression=expression,
        nodes=nodes,
        initial=initial,
        edges=sorted(edges.values(), key=lambda x: (order[x.source], order[x.target])),
        complete=g.complete,
        states_total=len(g.nodes),
    )


def lifecycle_candidates(
    spec_path: str, cfg_path: str | None, *, max_states: int = 10_000, timeout: float | None = 60, limit: int = 12
) -> list[str]:
    """Expressions whose lifecycle is worth drawing: 2..8 distinct values in the
    explored states and at least one step that changes the value.  Preference:
    one member's slice of a function variable (``timer[c1]``, ``current[c1].hasResult``),
    then string/boolean variables, then the rest; deterministic order.

    Only a suggestion list: it looks at the first ``max_states`` states (BFS order)
    so it stays fast on big models; :func:`lifecycle` then draws a chosen
    expression exactly (and says when its own exploration was truncated)."""
    g = _graph(spec_path, cfg_path, max_states, timeout)
    if not g.nodes:
        return []
    first = g.nodes[0].values
    paths: list[tuple[int, str, str, list]] = []  # (rank, text, var, steps)
    for var in sorted(first):
        v = first[var]
        t = v.get("t")
        if t in ("str", "bool", "model", "int"):
            paths.append((1 if t != "int" else 2, var, var, []))
        elif t in ("fn", "record", "seq") and v.get("v"):
            paths.append((3, var, var, []))
            if t == "record":
                for f, x in v["v"]:
                    paths.append((1 if x.get("t") in ("str", "bool", "model") else 2, f"{var}.{f}", var, [("field", {"t": "str", "v": f})]))
                continue
            if t == "fn":
                key, x = sorted(v["v"], key=lambda kv: format_value(canonical_value(kv[0])))[0]
            else:
                key, x = {"t": "int", "v": 1}, v["v"][0]
            kt = format_value(key)
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*|-?\d+|\"[^\"\\]*\"", kt):
                continue
            base = f"{var}[{kt}]"
            paths.append((0, base, var, [("index", key)]))
            fields: list[str] = []
            for n in g.nodes[:5000]:  # the member's value may be a record only in some states
                y = _apply(n.values.get(var, {}), ("index", key))
                if y is not None and y.get("t") == "record":
                    fields += [f for f, _ in y["v"] if f not in fields]
            for f in fields:
                paths.append((0, f"{base}.{f}", var, [("index", key), ("field", {"t": "str", "v": f})]))
    scored: list[tuple[int, str]] = []
    for rank, text, var, steps in paths:
        lc = _project(g, text, var, steps)
        values = [n for n in lc.nodes if not n.startswith("(")]
        if not 2 <= len(values) <= 8 or not any(e.source != e.target for e in lc.edges):
            continue
        scored.append((rank, text))
    scored.sort()
    return [t for _, t in scored[:limit]]


# ---------------------------------------------------------------------------- tour


def tour(spec_path: str, cfg_path: str | None, *, timeout: float | None = 120) -> TLCResult:
    """Shortest behavior in which every action that can happen happens at least once.

    The flattened next-state relation is extended with a history variable
    ``TLAVIZ_seen`` (the set of actions taken so far) and TLC (one worker,
    breadth-first) checks ``INVARIANT TLAVIZ_seen # <all actions>``; its
    counterexample is a shortest such behavior.  Actions that never happen
    (exhaustive coverage) are left out (named in the summary).  The search space
    is the reachable states times the subsets of actions seen (up to 2^k times
    larger), so big models may end with status ``timeout``.  Invariants,
    properties and deadlock are not checked; CONSTANTS, CONSTRAINT and
    ACTION_CONSTRAINT are kept.  Status ``ok`` (trace), ``not_found``,
    ``timeout`` or ``error``."""
    import time

    deadline = None if timeout is None else time.monotonic() + timeout
    spec, cfg = _tlc._require_cfg(spec_path, cfg_path)
    sections = _tlc._cfg_sections(_tlc._read_text(cfg))
    flat = _tlc._flat_behavior(spec, cfg, sections)
    if flat is None:
        msg = "Cannot isolate the individual actions of this spec, so no tour can be built."
        return TLCResult(status="error", summary=msg, errors=[msg])
    labels = sorted({flat.labels[a] for a in flat.acts})
    # which actions can happen at all (coverage of an exhaustive exploration)
    cov_body = flat.defs
    defs, lines = flat.behavior(_tlc.FLAT_NEXT)
    budget = None if deadline is None else max(1.0, (deadline - time.monotonic()) * 0.4)
    expl, _ = _tlc._run_wrapper(
        spec,
        cov_body + defs,
        _tlc._wrapper_cfg(sections, keep_behavior=False, extra=lines),
        timeout=budget,
        dump=False,
        extra_args=["-coverage", "1"],
    )
    dead: list[str] = []
    if expl.status == "ok" and expl.coverage:
        found: dict[str, int] = {}
        for c in expl.coverage:
            if c.kind != "action":
                continue
            name = flat.labels.get(c.action, c.action)
            found[name] = found.get(name, 0) + (c.found or 0)
        dead = [lab for lab in labels if found.get(lab) == 0]
    targets = [lab for lab in labels if lab not in dead]
    if not targets:
        return TLCResult(status="not_found", summary="No action can happen in this model.")
    variables = None
    try:
        from .review import _Ctx

        variables = _Ctx(spec, cfg).variables()
    except Exception:
        variables = None
    note = f" ({', '.join(dead)} can never happen and {'is' if len(dead) == 1 else 'are'} left out.)" if dead else ""
    # First look for a tour whose action steps all change something (no-op steps
    # make a poor example); only if none exists accept no-op steps.
    remaining = None if deadline is None else max(1.0, (deadline - time.monotonic()) * (0.6 if variables else 1.0))
    r = _tour_run(spec, sections, flat, targets, variables, remaining, note)
    if r.status == "not_found" and variables:
        remaining = None if deadline is None else max(1.0, deadline - time.monotonic())
        r = _tour_run(spec, sections, flat, targets, None, remaining, note)
        if r.status == "ok":
            r.summary += " Some actions only occur as steps that change nothing."
    return r


def _tour_run(spec, sections, flat, targets, require_change, timeout, note) -> TLCResult:
    from .review import _args_prelude

    index = {lab: i + 1 for i, lab in enumerate(targets)}
    rel, args_init, _ = _args_prelude(flat)
    body = "VARIABLE TLAVIZ_seen\n" + rel
    changed = f"~UNCHANGED <<{', '.join(require_change)}>>" if require_change else None
    for act in flat.acts:
        k = index.get(flat.labels[act])
        if k and changed:
            upd = f"IF {changed} THEN TLAVIZ_seen \\cup {{{k}}} ELSE TLAVIZ_seen"
        elif k:
            upd = f"TLAVIZ_seen \\cup {{{k}}}"
        else:
            upd = "TLAVIZ_seen"
        body += f"TLAVIZ_T_{act} == {act} /\\ TLAVIZ_seen' = {upd}\n"
    body += "TLAVIZ_TNext ==\n" + "\n".join(f"  \\/ TLAVIZ_T_{a}" for a in flat.acts) + "\n"
    all_set = "{" + ", ".join(str(i) for i in range(1, len(targets) + 1)) + "}"
    body += f"TLAVIZ_SeenInit == TLAVIZ_seen = {{}}{args_init}\nTLAVIZ_NotAll == TLAVIZ_seen # {all_set}\n"
    defs, lines = flat.behavior("TLAVIZ_TNext", extra_init="TLAVIZ_SeenInit")
    body += defs
    r, _ = _tlc._run_wrapper(
        spec,
        body,
        _tlc._wrapper_cfg(sections, keep_behavior=False, extra=lines + "INVARIANT TLAVIZ_NotAll\n"),
        timeout=timeout,
        dump=False,
    )
    tlabels = dict(flat.labels)
    for act in flat.acts:
        tlabels[f"TLAVIZ_T_{act}"] = flat.labels[act]
    from .review import _relabel_trace, _strip_var  # shared trace clean-up

    if r.status == "invariant_violated" and r.violated == "TLAVIZ_NotAll":
        trace = _strip_var(_strip_var(r.trace, "TLAVIZ_seen"), _tlc.ARGS_VAR)
        _relabel_trace(trace, tlabels)
        covered = {s.action for s in trace if s.action}
        if not set(targets) <= covered:
            r.status = "error"
            r.summary = "Internal check failed: the tour does not contain every action."
            r.errors.append(r.summary)
            return r
        r.trace, r.status, r.violated = trace, "ok", None
        r.summary = f"Shortest run in which all {len(targets)} actions happen: {len(trace) - 1} steps.{note}"
        return r
    if r.status == "ok":
        r.status = "not_found"
        r.summary = "No single run contains every action." + note
        return r
    r.trace = _strip_var(_strip_var(r.trace, "TLAVIZ_seen"), _tlc.ARGS_VAR)
    _relabel_trace(r.trace, tlabels)
    if r.status == "timeout":
        r.summary = (
            f"No tour found within the time limit (the search tracks which of the {len(targets)} actions "
            "were seen, which multiplies the state space)." + note
        )
    return r


# ---------------------------------------------------------------------------- precise labels for traces


def relabel_trace(
    spec_path: str,
    cfg_path: str | None,
    trace: list[TraceState],
    *,
    max_steps: int = 50,
    timeout: float | None = 120,
    with_args: bool = True,
) -> bool:
    """Replace imprecise action labels (e.g. ``Next``) of a trace from the original
    spec by the action(s) that produce each step, in place.

    For every step s -> t the successors of s are computed with the flattened
    relation (:func:`tlaviz.tlc.successors`); the step gets the label(s) of the
    successors equal to t (several labels are joined with " / ", sorted), and -
    with ``with_args`` - ``args`` lists every binding producing exactly t (never
    a guess when several do).  Without ``with_args``, steps whose label is
    already a known action are left alone.  Returns False (trace
    untouched) when the trace is longer than ``max_steps``, labels are not
    available or any step cannot be matched exactly."""
    import time

    spec, cfg = _tlc._require_cfg(spec_path, cfg_path)
    sections = _tlc._cfg_sections(_tlc._read_text(cfg))
    flat = _tlc._flat_behavior(spec, cfg, sections)
    if flat is None or len(trace) > max_steps:
        return False
    known = set(flat.labels.values()) if not with_args else set()
    by_index = {s.index: s for s in trace if s.kind == "state"}
    work: list[tuple[int, TraceState, dict]] = []  # (position, step, predecessor values)
    for pos in range(1, len(trace)):
        st = trace[pos]
        if st.kind == "stuttering" or st.action in known:
            continue
        prev = trace[pos - 1]
        if st.kind == "back_to_state":
            target = by_index.get(st.back_to or -1)
            if target is None:
                return False
        if not prev.values:
            return False
        work.append((pos, st, prev.values))
    if not work:
        return True
    deadline = None if timeout is None else time.monotonic() + timeout

    def one(item):
        pos, st, pv = item
        rem = None if deadline is None else max(1.0, deadline - time.monotonic())
        succ = _tlc.successors(spec, cfg, pv, timeout=rem, with_args=with_args)
        want = _tlc.state_id(st.values)
        match = [x for x in succ if x.node.id == want]
        args = [x.args for x in match] if match and all(x.args is not None for x in match) else None
        return pos, sorted({x.action for x in match if x.action}), args

    try:
        with ThreadPoolExecutor(max_workers=max(1, min(4, (os.cpu_count() or 2) // 2))) as pool:
            found = list(pool.map(one, work))
    except TLCError:
        return False
    if any(not acts for _, acts, _ in found):
        return False
    for pos, acts, args in found:
        trace[pos].action = " / ".join(acts)
        trace[pos].action_loc = None
        if args is not None:
            trace[pos].args = args
    return True
