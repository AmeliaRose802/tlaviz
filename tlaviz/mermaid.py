"""Mermaid diagram builders (pure and deterministic).

Every public function returns Mermaid source *without* the surrounding
```` ```mermaid ```` fence, or ``None`` when the diagram would not be meaningful.

Escaping strategy
-----------------
TLA+ text is full of characters that are syntax in Mermaid (``"[]{}()<>|#;``
...).  All user text is placed inside *quoted* labels and every character that
could be interpreted is replaced with a Mermaid entity code (``#quot;``,
``#lt;``, ``#35;`` ...), which Mermaid decodes only when drawing.  Node IDs are
never derived from user text alone: they are ``<prefix>_<sanitized name>`` (only
``[A-Za-z0-9_]``), with a deterministic numeric suffix on collision, so they can
never be Mermaid keywords (``end``, ``graph``, ``style`` ...) nor start with
``o``/``x`` (which Mermaid would read as edge markers).
"""

from __future__ import annotations

import re
from collections.abc import Iterable

from tlaviz.ir import (
    ROLE_ACTION,
    ROLE_ACTION_CONSTRAINT,
    ROLE_ACTION_FRAGMENT,
    ROLE_ACTION_GROUP,
    ROLE_CONSTRAINT,
    ROLE_FAIRNESS,
    ROLE_HELPER,
    ROLE_INIT,
    ROLE_INVARIANT,
    ROLE_NEXT,
    ROLE_PROPERTY,
    ROLE_SPEC,
    ROLE_TYPE_INVARIANT,
    ROLE_VARS_TUPLE,
    ActionNode,
    Definition,
    SpecIR,
    StateMachine,
)
from tlaviz.friendly import friendly_value, parse_and_friendly
from tlaviz.results import StateGraph, TLCResult

# Characters replaced by Mermaid entity codes inside labels.
_ENTITIES = {
    "#": "#35;",
    '"': "#quot;",
    "<": "#lt;",
    ">": "#gt;",
    "&": "#amp;",
    "|": "#124;",
    ";": "#59;",
    "`": "#96;",
    "%": "#37;",  # "%%" starts a comment anywhere on a line, even inside quotes
}
# Extra characters for unquoted text (stateDiagram transition labels / notes).
_UNQUOTED_ENTITIES = {**_ENTITIES, ":": "#58;"}
_ESC_RE = re.compile("|".join(re.escape(k) for k in _ENTITIES))
_UNQUOTED_RE = re.compile("|".join(re.escape(k) for k in _UNQUOTED_ENTITIES))

MAX_LABEL = 80


def esc(text: str, *, max_len: int | None = None, unquoted: bool = False) -> str:
    """Escape arbitrary text for use inside a quoted Mermaid label.

    Whitespace runs (including newlines) collapse to one space; the result is
    optionally truncated to ``max_len`` characters (with ``…``) *before*
    escaping so entity codes are never cut in half.  ``unquoted=True`` is for
    text that Mermaid does not quote (stateDiagram transition labels and notes).
    """
    text = " ".join(str(text).split())
    if max_len is not None and len(text) > max_len:
        text = text[: max_len - 1].rstrip() + "…"
    if unquoted:
        return _UNQUOTED_RE.sub(lambda m: _UNQUOTED_ENTITIES[m.group()], text)
    return _ESC_RE.sub(lambda m: _ENTITIES[m.group()], text)


def esc_lines(lines: Iterable[str], *, max_len: int | None = None) -> str:
    """Escape several lines and join them with ``<br/>``."""
    return "<br/>".join(esc(line, max_len=max_len) for line in lines)


class IdMaker:
    """Deterministic, collision-free, keyword-safe Mermaid node IDs."""

    def __init__(self) -> None:
        self._by_key: dict[tuple[str, str], str] = {}
        self._used: set[str] = set()

    def __call__(self, prefix: str, name: str) -> str:
        key = (prefix, name)
        if key in self._by_key:
            return self._by_key[key]
        base = prefix + "_" + (re.sub(r"[^A-Za-z0-9_]", "_", name) or "x")
        ident, n = base, 2
        while ident in self._used:
            ident = f"{base}_{n}"
            n += 1
        self._used.add(ident)
        self._by_key[key] = ident
        return ident


def _all_definitions(spec: SpecIR) -> list[tuple[str, Definition]]:
    out = []
    for mod_name in _module_order(spec):
        for d in spec.modules[mod_name].definitions:
            out.append((mod_name, d))
    return out


def own_modules(spec: SpecIR) -> list[str]:
    """The model's own modules: the root plus every user module it EXTENDS (transitively), root
    first, breadth-first in EXTENDS order.  Modules that are only INSTANCEd describe *other*
    systems (e.g. the simple spec of a refinement): their variables, actions and rules are not
    part of this model's state.  Same rule as ``ownModules()`` in the web UI."""
    order: list[str] = []
    queue = [spec.root] if spec.root in spec.modules else []
    while queue:
        cur = queue.pop(0)
        if cur in order or cur not in spec.modules:
            continue
        order.append(cur)
        queue.extend(e for e in spec.modules[cur].extends if e in spec.modules and e not in order)
    return order


def instanced_modules(spec: SpecIR) -> list[str]:
    """User modules that are only used through INSTANCE (not part of the model's own state)."""
    own = set(own_modules(spec))
    return sorted(m for m in spec.modules if m not in own)


def _module_order(spec: SpecIR) -> list[str]:
    """The model's own modules (see :func:`own_modules`)."""
    return own_modules(spec)


ACTION_STEP = ROLE_ACTION  # performs a step itself (e.g. ``a1(self)``)
ACTION_GROUP = ROLE_ACTION_GROUP  # a choice among other actions (e.g. ``proc(self)``)
ACTION_FRAGMENT = ROLE_ACTION_FRAGMENT  # used only inside actions (e.g. ``ApplyWrite(g, r)``)
ACTION_ROLES = (ACTION_GROUP, ACTION_STEP, ACTION_FRAGMENT)  # precedence if several are present


def action_kind(d: Definition) -> str | None:
    """The action kind of a definition (``None`` if it is not an action of any kind)."""
    for role in ACTION_ROLES:
        if role in d.roles:
            return role
    return None


def action_definitions(spec: SpecIR, *, kinds: Iterable[str] | None = None) -> list[Definition]:
    """Definitions with an action role (all kinds by default), in module/source order,
    deduplicated by name."""
    wanted = set(kinds) if kinds is not None else set(ACTION_ROLES)
    seen: set[str] = set()
    out = []
    for _mod, d in _all_definitions(spec):
        if action_kind(d) in wanted and d.name not in seen:
            seen.add(d.name)
            out.append(d)
    return out


def _signature(d: Definition) -> str:
    if not d.params:
        return d.name
    params = ", ".join(p.name + (("(" + ", ".join("_" * p.arity) + ")") if p.arity else "") for p in d.params)
    if d.is_function:
        return f"{d.name}[{params}]"
    return f"{d.name}({params})"


def _variable_names(spec: SpecIR) -> list[str]:
    names: list[str] = []
    for mod_name in _module_order(spec):
        for v in spec.modules[mod_name].variables:
            if v.name not in names:
                names.append(v.name)
    return names


# ---------------------------------------------------------------------------
# Module graph
# ---------------------------------------------------------------------------


def module_graph(spec: SpecIR, *, refinements: list | None = None) -> str | None:
    """EXTENDS (solid) / INSTANCE (dashed) edges between modules.

    An INSTANCE that a definition claims the model refines (``Claim == Inst!Spec``) is drawn as a thick
    "behaves like" edge naming the claim and what checks it - a one-way relation (every behavior of this
    model, seen through the mapping, is allowed by the simpler spec), never an equivalence."""
    edges = sorted(set(spec.module_edges))
    if not edges:
        return None
    if refinements is None:
        try:
            from .refinement import refinements as _find

            refinements = _find(spec)
        except Exception:  # pragma: no cover - refinement analysis unavailable
            refinements = []
    claims: dict[tuple[str, str], list] = {}
    for r in refinements or []:
        if r.claim_definitions:
            claims.setdefault((r.impl_module, r.abstract_module), []).append(r)
    ids = IdMaker()
    nodes: list[str] = []
    for src, dst, _ in edges:
        for m in (src, dst):
            if m not in nodes:
                nodes.append(m)
    std = set(spec.standard_modules)
    lines = ["flowchart BT"]
    for m in nodes:
        cls = "root" if m == spec.root else ("std" if m in std and m not in spec.modules else "user")
        lines.append(f'    {ids("mod", m)}["{esc(m)}"]:::{cls}')
    link = 0
    claim_links: list[int] = []
    for src, dst, kind in edges:
        rs = claims.get((src, dst)) if kind == "instance" else None
        if rs:
            names = ", ".join(n for r in rs for n in r.claim_definitions)
            setups = sorted({c for r in rs for c in r.checked_by_cfg})
            theorems = sorted({t for r in rs for t in r.checked_by_theorem})
            if theorems:
                how = "proof " + ", ".join(theorems)
            elif setups:
                how = f"checked in {len(setups)} setup{'s' if len(setups) != 1 else ''}"
            else:
                how = "not checked by anything"
            label = f"behaves like (claim {names}; {how})"
            lines.append(f'    {ids("mod", src)} ==>|"{esc(label)}"| {ids("mod", dst)}')
            claim_links.append(link)
        else:
            arrow = "-->" if kind == "extends" else "-.->"
            lines.append(f'    {ids("mod", src)} {arrow}|"{esc(kind.upper())}"| {ids("mod", dst)}')
        link += 1
    lines += [
        "    classDef root fill:#dbeafe,stroke:#1d4ed8,stroke-width:2px,color:#1e3a8a",
        "    classDef user fill:#ecfdf5,stroke:#047857,color:#064e3b",
        "    classDef std fill:#f3f4f6,stroke:#9ca3af,stroke-dasharray:4 3,color:#4b5563",
    ]
    for i in claim_links:
        lines.append(f"    linkStyle {i} stroke:#7c3aed,stroke-width:3px")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Action → variable graph
# ---------------------------------------------------------------------------


def action_variable_graph(spec: SpecIR, *, include_reads: bool | None = None, max_edges: int = 60) -> str | None:
    """Actions → variables they may modify (solid) or only read (dotted).

    Variables that are left UNCHANGED are omitted.  When the diagram would
    have more than ``max_edges`` edges and ``include_reads`` is not forced, read
    edges are dropped (the Markdown matrix still has them).
    """
    actions = action_definitions(spec, kinds=[ACTION_STEP])
    variables = _variable_names(spec)
    if not actions or not variables:
        return None
    writes = [(a, v) for a in actions for v in a.vars_primed if v in variables]
    reads = [(a, v) for a in actions for v in a.vars_read if v in variables and v not in a.vars_primed]
    if include_reads is None:
        include_reads = len(writes) + len(reads) <= max_edges
    ids = IdMaker()
    # No subgraphs: they force orthogonal routing that turns into a tangle on big specs.
    lines = ["flowchart LR"]
    for a in actions:
        label = esc(_signature(a)) + (" ⚠" if a.uncertain else "")
        cls = "uncertain" if a.uncertain else "action"
        lines.append(f'    {ids("act", a.name)}(["{label}"]):::{cls}')
    for v in variables:
        lines.append(f'    {ids("var", v)}[("{esc(v)}")]:::variable')
    link_styles: list[str] = []
    n = 0
    for a, v in writes:
        lines.append(f'    {ids("act", a.name)} --> {ids("var", v)}')
        n += 1
    if include_reads:
        read_idx = []
        for a, v in reads:
            lines.append(f'    {ids("act", a.name)} -.- {ids("var", v)}')
            read_idx.append(n)
            n += 1
        if read_idx:
            link_styles.append(f"    linkStyle {','.join(map(str, read_idx))} stroke:#9ca3af,stroke-width:1px")
    if n == 0:
        return None
    lines += link_styles
    lines += [
        "    classDef action fill:#fef3c7,stroke:#b45309,color:#78350f",
        "    classDef uncertain fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d",
        "    classDef variable fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Next-state relation tree
# ---------------------------------------------------------------------------


def _has_structure(node: ActionNode) -> bool:
    return any(c.kind in ("or", "exists", "call", "and") for c in node.children)


def _split_top_level(text: str) -> list[str]:
    parts, depth, cur, i = [], 0, [], 0
    while i < len(text):
        two = text[i:i + 2]
        if two in ("<<", ">>"):
            depth += 1 if two == "<<" else -1
            cur.append(two)
            i += 2
            continue
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
        i += 1
    parts.append("".join(cur))
    return [p.strip() for p in parts]


_BOUND_RE = re.compile(r"^(?P<name>[A-Za-z_][A-Za-z0-9_]*|<<[A-Za-z0-9_\s,]+>>)\s*\\in\s+(?P<set>.+)$", re.S)
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


def plain_bounds(text: str) -> list[tuple[list[str], str]] | None:
    """Parse quantifier bounds like ``c, d \\in S, op \\in Ops`` into [(["c", "d"], "S"), (["op"], "Ops")].

    Returns None when the text is not a plain list of ``names \\in set`` bounds (the caller then shows
    the verbatim TLA+)."""
    pending: list[str] = []
    out: list[tuple[list[str], str]] = []
    for part in _split_top_level(" ".join(text.split())):
        m = _BOUND_RE.match(part)
        if m:
            out.append((pending + [m.group("name")], m.group("set").strip()))
            pending = []
        elif _IDENT_RE.match(part):
            pending.append(part)
        else:
            return None
    if pending or not out:
        return None
    return out


_NAME_RE = r"[A-Za-z_][A-Za-z0-9_]*"


def plain_set(text: str) -> str:
    """Words for simple set expressions over plain names; anything else is returned verbatim.

    ``A \\cup B \\cup C`` -> "A, B or C" (union: in any of them), ``A \\cap B`` -> "both A and B",
    ``A \\ B`` -> "A except B", ``a..b`` -> "the numbers a to b"."""
    t = " ".join(text.split())
    parts = [x.strip() for x in re.split(r"\\(?:cup|union)(?![A-Za-z0-9_])", t)]
    if len(parts) > 1 and all(re.fullmatch(_NAME_RE, x) for x in parts):
        return ", ".join(parts[:-1]) + " or " + parts[-1]
    parts = [x.strip() for x in re.split(r"\\(?:cap|intersect)(?![A-Za-z0-9_])", t)]
    if len(parts) == 2 and all(re.fullmatch(_NAME_RE, x) for x in parts):
        return f"the ones in both {parts[0]} and {parts[1]}"
    m = re.fullmatch(rf"({_NAME_RE})\s*\\\s*({_NAME_RE})", t)
    if m:
        return f"{m.group(1)} except {m.group(2)}"
    m = re.fullmatch(r"(-?\w+)\s*\.\.\s*(-?\w+)", t)
    if m:
        return f"the numbers {m.group(1)} to {m.group(2)}"
    # Picking from a union = picking from any of its parts, whatever they are; split only at the top level.
    top = _split_top_level_op(t, ("\\cup", "\\union"))
    if len(top) > 1:
        return ", ".join(top[:-1]) + " or " + top[-1]
    return t


def _split_top_level_op(text: str, ops: tuple[str, ...]) -> list[str]:
    parts, depth, cur, i = [], 0, [], 0
    while i < len(text):
        if text[i] in "([{":
            depth += 1
        elif text[i] in ")]}":
            depth -= 1
        op = next((o for o in ops if depth == 0 and text.startswith(o, i)
                   and not (i + len(o) < len(text) and (text[i + len(o)].isalnum() or text[i + len(o)] == "_"))), None)
        if op:
            parts.append("".join(cur).strip())
            cur = []
            i += len(op)
            continue
        cur.append(text[i])
        i += 1
    parts.append("".join(cur).strip())
    return parts if all(parts) else [text]


def bounds_phrase(text: str) -> str:
    """Plain-English text for a choice point, e.g. "pick any v from Values" (no math symbols)."""
    parsed = plain_bounds(text)
    if parsed is None:
        return "pick values: " + " ".join(text.split())
    return "pick any " + " and ".join(", ".join(names) + " from " + plain_set(s) for names, s in parsed)


def next_tree(spec: SpecIR, *, max_nodes: int = 120) -> str | None:
    """The decomposition of Next into alternatives, choices of values, and actions."""
    root = spec.next_tree
    if root is None:
        return None
    kind_of = {d.name: action_kind(d) for d in action_definitions(spec)}
    lines = ["flowchart TD"]
    counter = [0]
    truncated = [False]

    def node_id() -> str:
        counter[0] += 1
        return f"nt{counter[0]}"

    def emit(node: ActionNode, depth: int) -> str:
        nid = node_id()
        warn = " ⚠" if node.uncertain else ""
        if node.kind == "or":
            lines.append(f'    {nid}{{"one of these happens{warn}"}}:::orNode')
        elif node.kind == "and":
            lines.append(f'    {nid}["all of these together{warn}"]:::andNode')
        elif node.kind == "exists":
            bounds = node.bounds if node.bounds is not None else node.text
            lines.append(f'    {nid}{{{{"{esc(bounds_phrase(bounds), max_len=MAX_LABEL)}{warn}"}}}}:::existsNode')
        elif node.kind == "call":
            name = node.name or node.text
            text = name + ("(" + ", ".join(node.args) + ")" if node.args else "")
            cls = "actionNode" if kind_of.get(name) in (ACTION_STEP, ACTION_FRAGMENT) else "callNode"
            lines.append(f'    {nid}(["{esc(text, max_len=MAX_LABEL)}{warn}"]):::{cls}')
        else:
            lines.append(f'    {nid}["{esc(node.text, max_len=MAX_LABEL)}{warn}"]:::leafNode')
        expand = node.kind != "call" or _has_structure(node)
        if expand:
            for child in node.children:
                if counter[0] >= max_nodes:
                    if not truncated[0]:
                        truncated[0] = True
                        tid = node_id()
                        lines.append(f'    {tid}["… diagram truncated ({max_nodes} nodes)"]:::truncNode')
                        lines.append(f"    {nid} -.- {tid}")
                    break
                cid = emit(child, depth + 1)
                lines.append(f"    {nid} --> {cid}")
        return nid

    emit(root, 0)
    lines += [
        "    classDef orNode fill:#ede9fe,stroke:#6d28d9,color:#4c1d95",
        "    classDef andNode fill:#f5f5f4,stroke:#57534e,color:#292524",
        "    classDef existsNode fill:#e0f2fe,stroke:#0369a1,color:#0c4a6e",
        "    classDef actionNode fill:#fef3c7,stroke:#b45309,stroke-width:2px,color:#78350f",
        "    classDef callNode fill:#fff7ed,stroke:#c2410c,color:#7c2d12",
        "    classDef leafNode fill:#ffffff,stroke:#a8a29e,color:#44403c",
        "    classDef truncNode fill:#fef2f2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Definition call graph
# ---------------------------------------------------------------------------

# Priority order for choosing a node's display class.
_ROLE_CLASSES = [
    (ROLE_SPEC, "spec"),
    (ROLE_INIT, "init"),
    (ROLE_NEXT, "next"),
    (ROLE_ACTION, "action"),
    (ROLE_ACTION_GROUP, "actionGroup"),
    (ROLE_ACTION_FRAGMENT, "action"),
    (ROLE_TYPE_INVARIANT, "invariant"),
    (ROLE_INVARIANT, "invariant"),
    (ROLE_PROPERTY, "property"),
    (ROLE_FAIRNESS, "property"),
    (ROLE_CONSTRAINT, "constraint"),
    (ROLE_ACTION_CONSTRAINT, "constraint"),
    (ROLE_VARS_TUPLE, "varsTuple"),
    (ROLE_HELPER, "helper"),
]

CALL_GRAPH_LEGEND = [
    ("spec", "Spec (temporal formula)"),
    ("init", "Init"),
    ("next", "Next"),
    ("action", "action / action fragment"),
    ("actionGroup", "action group"),
    ("invariant", "invariant"),
    ("property", "property / fairness"),
    ("constraint", "state/action constraint"),
    ("varsTuple", "variables tuple"),
    ("helper", "helper"),
]


def role_class(d: Definition) -> str:
    for role, cls in _ROLE_CLASSES:
        if role in d.roles:
            return cls
    return "helper"


def call_graph(spec: SpecIR) -> str | None:
    """User definitions and which other user definitions they reference."""
    defs = _all_definitions(spec)
    if not defs:
        return None
    by_name: dict[str, list[tuple[str, Definition]]] = {}
    for mod, d in defs:
        by_name.setdefault(d.name, []).append((mod, d))

    def resolve(mod: str, name: str) -> tuple[str, Definition] | None:
        cands = by_name.get(name)
        if not cands:
            return None
        for c in cands:
            if c[0] == mod:
                return c
        return cands[0]

    edges: list[tuple[tuple[str, str], tuple[str, str]]] = []
    for mod, d in defs:
        for callee in d.calls:
            target = resolve(mod, callee)
            if target is not None and (target[0], target[1].name) != (mod, d.name):
                edges.append(((mod, d.name), (target[0], target[1].name)))
    if not edges:
        return None
    involved = {e[0] for e in edges} | {e[1] for e in edges}
    ids = IdMaker()
    # No subgraphs per module: they force orthogonal routing that tangles big graphs.
    # Names defined in several modules are qualified as Module.Name.
    lines = ["flowchart LR"]
    for mod in _module_order(spec):
        for m, d in defs:
            if m != mod or (m, d.name) not in involved:
                continue
            name = f"{m}.{d.name}" if len(by_name[d.name]) > 1 else d.name
            label = esc(name) + (" ⚠" if d.uncertain else "")
            lines.append(f'    {ids("def", m + "." + d.name)}["{label}"]:::{role_class(d)}')
    for (sm, sn), (tm, tn) in edges:
        lines.append(f'    {ids("def", sm + "." + sn)} --> {ids("def", tm + "." + tn)}')
    lines += [
        "    classDef spec fill:#ede9fe,stroke:#6d28d9,stroke-width:2px,color:#4c1d95",
        "    classDef init fill:#dcfce7,stroke:#15803d,stroke-width:2px,color:#14532d",
        "    classDef next fill:#fce7f3,stroke:#be185d,stroke-width:2px,color:#831843",
        "    classDef action fill:#fef3c7,stroke:#b45309,color:#78350f",
        "    classDef actionGroup fill:#fff7ed,stroke:#c2410c,stroke-dasharray:4 3,color:#7c2d12",
        "    classDef invariant fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a",
        "    classDef property fill:#e0e7ff,stroke:#4338ca,color:#312e81",
        "    classDef constraint fill:#ffedd5,stroke:#c2410c,color:#7c2d12",
        "    classDef varsTuple fill:#f0fdfa,stroke:#0f766e,color:#134e4a",
        "    classDef helper fill:#f9fafb,stroke:#9ca3af,color:#374151",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Control-state machines
# ---------------------------------------------------------------------------


def state_machine(sm: StateMachine) -> str:
    """``stateDiagram-v2`` for a control-state variable (e.g. PlusCal ``pc``)."""
    ids = IdMaker()
    lines = ["stateDiagram-v2"]
    states = list(sm.states)
    for s in list(sm.initial) + list(sm.terminal) + [t.source for t in sm.transitions] + [t.target for t in sm.transitions]:
        if s not in states:
            states.append(s)
    for s in states:
        lines.append(f'    state "{esc(s)}" as {ids("st", s)}')
    for s in sm.initial:
        lines.append(f"    [*] --> {ids('st', s)}")
    grouped: dict[tuple[str, str], list[str]] = {}
    for t in sm.transitions:
        acts = grouped.setdefault((t.source, t.target), [])
        if t.action not in acts:
            acts.append(t.action)
    for (src, dst), acts in grouped.items():
        lines.append(f"    {ids('st', src)} --> {ids('st', dst)} : {esc(', '.join(acts), max_len=MAX_LABEL, unquoted=True)}")
    for s in sm.terminal:
        lines.append(f"    {ids('st', s)} --> [*]")
    if not sm.complete and states:
        note = "Incomplete: some actions touching " + sm.variable + " could not be resolved"
        if sm.unresolved_actions:
            note += " (" + ", ".join(sm.unresolved_actions) + ")"
        lines.append(f"    note right of {ids('st', states[0])} : {esc(note, max_len=160, unquoted=True)}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# State graph (from TLC)
# ---------------------------------------------------------------------------


def _short_values(values: dict, *, max_vars: int = 8, max_len: int = 40) -> list[str]:
    items = sorted(values.items())
    out = [esc(f"{k} = {friendly_value(v, max_len=max_len)}") for k, v in items[:max_vars]]
    if len(items) > max_vars:
        out.append(esc(f"… +{len(items) - max_vars} more"))
    return out


def state_graph(graph: StateGraph, *, max_nodes: int = 60) -> str | None:
    """Reachable state graph as a flowchart; ``None`` if empty or larger than ``max_nodes``."""
    if not graph.nodes or len(graph.nodes) > max_nodes:
        return None
    # Short sequential IDs (TLC's fingerprints are long); order follows graph.nodes.
    seq = {node.id: f"s{i}" for i, node in enumerate(graph.nodes, 1)}

    def ids(_prefix: str, node_id: str) -> str:
        return seq[node_id]

    lines = ["flowchart TD"]
    for node in graph.nodes:
        label = "<br/>".join(_short_values(node.values))
        cls = "initState" if node.initial else "state"
        lines.append(f'    {ids("s", node.id)}["{label}"]:::{cls}')
    known = {n.id for n in graph.nodes}
    grouped: dict[tuple[str, str], list[str]] = {}
    for e in graph.edges:
        if e.source in known and e.target in known:
            acts = grouped.setdefault((e.source, e.target), [])
            name = e.action or ""
            if name not in acts:
                acts.append(name)
    for (src, dst), acts in grouped.items():
        label = ", ".join(a for a in acts if a)
        if label:
            lines.append(f'    {ids("s", src)} -->|"{esc(label, max_len=MAX_LABEL)}"| {ids("s", dst)}')
        else:
            lines.append(f"    {ids('s', src)} --> {ids('s', dst)}")
    if not graph.complete:
        lines.append('    trunc_notice["… exploration truncated: more states exist"]:::truncNode')
    lines += [
        "    classDef state fill:#ffffff,stroke:#6b7280,color:#111827",
        "    classDef initState fill:#dcfce7,stroke:#15803d,stroke-width:3px,color:#14532d",
        "    classDef truncNode fill:#fef2f2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Counterexample trace
# ---------------------------------------------------------------------------


def trace_sequence(result: TLCResult, *, max_states: int = 60, max_len: int = 60) -> str | None:
    """A counterexample as a vertical chain of states.

    The first state lists every variable; later states list only the variables
    that changed (bold), with the action that produced them on the incoming
    edge.  A lasso ("Back to state N") is drawn as a dashed back-edge, and
    stuttering as a dashed self-loop.
    """
    trace = result.trace
    if not trace:
        return None
    lines = ["flowchart TD"]
    real = [s for s in trace if s.kind == "state"]
    shown = real[:max_states]
    prev_values: dict | None = None
    prev_id: str | None = None
    for st in shown:
        sid = f"t{st.index}"
        head = f"<b>State {st.index}</b>"
        if prev_values is None:
            body = [esc(f"{k} = {friendly_value(v, max_len=max_len)}") for k, v in sorted(st.values.items())]
        else:
            changed = sorted(k for k in st.values if st.values.get(k) != prev_values.get(k))
            body = [f"<b>{esc(f'{k} = {friendly_value(st.values[k], max_len=max_len)}')}</b>" for k in changed if k in st.values]
            unchanged = len(st.values) - len(body)
            if unchanged:
                body.append(f"<i>{unchanged} unchanged</i>")
            if not body:
                body.append("<i>no change</i>")
        cls = "initState" if prev_values is None else "state"
        lines.append(f'    {sid}["{head}<br/>{"<br/>".join(body)}"]:::{cls}')
        if prev_id is not None:
            act = st.action or "?"
            lines.append(f'    {prev_id} -->|"{esc(act, max_len=MAX_LABEL)}"| {sid}')
        prev_values, prev_id = st.values, sid
    if len(real) > len(shown):
        lines.append(f'    t_more["… {len(real) - len(shown)} more states"]:::truncNode')
        lines.append(f"    {prev_id} -.- t_more")
    elif prev_id is not None:
        for st in trace:
            if st.kind == "stuttering":
                lines.append(f'    {prev_id} -.->|"stuttering"| {prev_id}')
            elif st.kind == "back_to_state" and st.back_to is not None and st.back_to <= len(shown):
                lines.append(f'    {prev_id} -.->|"{esc(f"back to state {st.back_to}")}"| t{st.back_to}')
    if result.status in ("invariant_violated", "property_violated", "deadlock") and prev_id is not None and len(real) == len(shown):
        lines.append(f"    class {prev_id} badState")
    lines += [
        "    classDef state fill:#ffffff,stroke:#6b7280,color:#111827,text-align:left",
        "    classDef initState fill:#dcfce7,stroke:#15803d,stroke-width:2px,color:#14532d",
        "    classDef badState fill:#fee2e2,stroke:#b91c1c,stroke-width:3px,color:#7f1d1d",
        "    classDef truncNode fill:#fef2f2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Design visualization (reviewer's guide): whiteboard picture, example runs, lifecycles
# ---------------------------------------------------------------------------

_COLLAPSE_STATE = 6  # more owned variables than this -> one node listing them


def _prose_plain(p) -> str:
    """Prose (review_types.Prose) as plain text without inline markup."""
    if p is None:
        return ""
    text = re.sub(r"\{\{path:(?:def|var|const|action|bound):[^|}]*\|(.*?)\}\}(?!\})", r"\1", p.text)
    text = re.sub(r"\{\{(?:def|var|const|action):([^}]*)\}\}", r"\1", text)
    return text.replace("`", "")


def _short_type(p, max_len: int = 32) -> str:
    text = " ".join(_prose_plain(p).split())
    return text if len(text) <= max_len else text[: max_len - 1].rstrip() + "…"


def _actor_title(actor) -> str:
    members = ", ".join(actor.members)
    return f"{actor.name} ({members})" if members else actor.name


def is_loss_action(role) -> bool:
    """A step with no participant that only takes messages out of channels (message loss)."""
    return (role.kind == "environment" and not role.sends and not role.writes
            and bool(role.receives or role.removes))


def design_diagram(design, *, highlight: dict | None = None) -> str:
    """The design as a whiteboard picture.

    One box per kind of participant (actor) holding the state it owns, a
    "Shared state" box for global variables, message channels as queues between
    them, and the steps as labelled arrows: sender → channel → receiver.  Steps
    without an actor come from an "Environment / network" node; message loss
    goes to a dashed "lost" node.  State is green when some rule checks it and
    amber when no rule does.
    """
    hl_vars = set((highlight or {}).get("variables", []))
    hl_actions = set((highlight or {}).get("actions", []))
    ids = IdMaker()
    lines = ["flowchart LR"]
    pieces = {p.variable: p for p in design.state}
    channels = {c.variable: c for c in design.channels}
    actor_names = [a.name for a in design.actors]
    roles = list(design.actions)
    hl_nodes: list[str] = []

    def state_class(var: str) -> str:
        p = pieces.get(var)
        return "checked" if p is not None and p.checked_by else "unchecked"

    def state_label(var: str) -> str:
        p = pieces.get(var)
        name = esc(var)
        if var in hl_vars:
            name = f"<b>{name}</b>"
        t = _short_type(p.type_prose) if p is not None and p.type_prose else ""
        return name + (f"<br/><small>{esc(t)}</small>" if t else "")

    def add_state_group(group_id: str, title: str, variables: list[str], steps: list[str]) -> None:
        lines.append(f'    subgraph {group_id}["{esc(title)}"]')
        lines.append("        direction TB")
        if len(variables) > _COLLAPSE_STATE:
            n_checked = sum(1 for v in variables if state_class(v) == "checked")
            label = "<br/>".join((f"<b>{esc(v)}</b>" if v in hl_vars else esc(v))
                                 + ("" if state_class(v) == "checked" else " ⚠") for v in variables)
            nid = ids("st", group_id)
            cls = "checked" if n_checked == len(variables) else ("mixed" if n_checked else "unchecked")
            lines.append(f'        {nid}["{label}"]:::{cls}')
            if hl_vars & set(variables):
                hl_nodes.append(nid)
        else:
            for v in variables:
                nid = ids("st", v)
                lines.append(f'        {nid}["{state_label(v)}"]:::{state_class(v)}')
                if v in hl_vars:
                    hl_nodes.append(nid)
        if steps:
            label = "steps: " + ", ".join(steps)
            lines.append(f'        {ids("steps", group_id)}(["{esc(label, max_len=120)}"]):::steps')
        lines.append("    end")

    # Actor boxes and shared state
    group_of: dict[str | None, str] = {}
    for a in design.actors:
        gid = ids("actor", a.name)
        group_of[a.name] = gid
        owned = [p.variable for p in design.state if p.owner == a.name and not p.is_channel
                 and p.variable not in channels]
        steps = [r.action for r in roles if r.actor == a.name]
        add_state_group(gid, _actor_title(a), owned, steps)
    shared = [p.variable for p in design.state
              if (p.owner is None or p.owner not in actor_names) and not p.is_channel and p.variable not in channels]
    if shared:
        gid = ids("grp", "shared")
        group_of["__shared__"] = gid
        add_state_group(gid, "Shared state", shared, [])

    # Channels
    for c in design.channels:
        p = pieces.get(c.variable)
        checked = p is not None and p.checked_by
        name = esc(c.variable)
        if c.variable in hl_vars:
            name = f"<b>{name}</b>"
        fields = esc(", ".join(c.fields), max_len=40) if c.fields else ""
        label = name + (f"<br/><small>{fields}</small>" if fields else "")
        nid = ids("ch", c.variable)
        lines.append(f'    {nid}[("{label}")]:::{"channel" if checked else "channelUnchecked"}')
        if c.variable in hl_vars:
            hl_nodes.append(nid)

    def is_loss(role) -> bool:
        return is_loss_action(role)

    def endpoint(role) -> str:
        if role.actor and role.actor in group_of:
            return group_of[role.actor]
        return ids("env", "environment")

    # Edges: (source, target, style) -> action names
    edges: dict[tuple[str, str, str], list[str]] = {}

    def add_edge(src: str, dst: str, style: str, action: str) -> None:
        acts = edges.setdefault((src, dst, style), [])
        if action not in acts:
            acts.append(action)

    need_env = need_lost = False
    for r in roles:
        if is_loss(r):
            for ch in sorted(set(r.receives) | set(r.removes), key=(list(r.receives) + list(r.removes)).index):
                if ch in channels:
                    add_edge(ids("ch", ch), ids("lost", "lost"), "dashed", r.action)
                    need_lost = True
            continue
        for ch in r.sends:
            if ch in channels:
                add_edge(endpoint(r), ids("ch", ch), "solid", r.action)
                need_env |= not (r.actor and r.actor in group_of)
        for ch in r.receives:
            if ch in channels:
                add_edge(ids("ch", ch), endpoint(r), "solid", r.action)
                need_env |= not (r.actor and r.actor in group_of)
        for ch in r.removes:
            if ch in channels and ch not in r.receives:
                if r.kind == "environment" or not (r.actor and r.actor in group_of):
                    add_edge(ids("ch", ch), ids("lost", "lost"), "dashed", r.action)
                    need_lost = True
                else:
                    add_edge(ids("ch", ch), endpoint(r), "solid", r.action)
        if "__shared__" in group_of:
            shared_written = [w for w in r.writes if w in shared]
            if shared_written:
                add_edge(endpoint(r), group_of["__shared__"], "dotted", r.action)
                need_env |= not (r.actor and r.actor in group_of)
    if need_env:
        lines.append(f'    {ids("env", "environment")}(("Environment / network")):::env')
    if need_lost:
        lines.append(f'    {ids("lost", "lost")}(["lost"]):::lost')
    hl_links = []
    for i, ((src, dst, style), acts) in enumerate(edges.items()):
        label = esc(", ".join(acts), max_len=60)
        arrow = {"solid": "-->", "dashed": "-.->", "dotted": "-.->"}[style]
        lines.append(f'    {src} {arrow}|"{label}"| {dst}')
        if hl_actions & set(acts):
            hl_links.append(str(i))
    for nid in hl_nodes:
        lines.append(f"    class {nid} hl")
    if hl_links:
        lines.append(f"    linkStyle {','.join(hl_links)} stroke:#7c3aed,stroke-width:3px")
    lines += [
        "    classDef checked fill:#dcfce7,stroke:#15803d,color:#14532d",
        "    classDef unchecked fill:#fef3c7,stroke:#b45309,color:#78350f",
        "    classDef mixed fill:#f7fee7,stroke:#b45309,stroke-dasharray:4 3,color:#365314",
        "    classDef channel fill:#e0f2fe,stroke:#0369a1,color:#0c4a6e",
        "    classDef channelUnchecked fill:#e0f2fe,stroke:#d97706,stroke-width:3px,color:#0c4a6e",
        "    classDef steps fill:#ffffff,stroke:#9ca3af,stroke-dasharray:3 3,color:#374151",
        "    classDef env fill:#f3f4f6,stroke:#6b7280,color:#374151",
        "    classDef lost fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d",
        "    classDef hl stroke:#7c3aed,stroke-width:4px",
    ]
    return "\n".join(lines)


def _compact_value(v, max_len: int = 48) -> str:
    """Friendly one-line value for diagram labels (whole elements dropped, never cut mid-token)."""
    return friendly_value(v, max_len=max_len)


def _change_text(c) -> str:
    target = f"{c.variable}[{c.key}]" if c.key is not None else c.variable
    before = _compact_value(c.before, 24) if c.before is not None else "—"
    after = _compact_value(c.after, 24) if c.after is not None else "—"
    return f"{target}: {before} → {after}"


def sequence_diagram(design, events, *, back_to: int | None = None, max_events: int = 60) -> str:
    """A real run as a ``sequenceDiagram``: one lifeline per actor instance (c1, c2, ...)
    plus "Network"; arrows for messages sent into / taken out of channels, notes for
    each participant's own state changes, a note for lost messages and for loops."""
    ids = IdMaker()
    order: list[tuple[str, str]] = []  # (participant id, label)
    seen: set[str] = set()
    actor_of_member = {m: a.name for a in design.actors for m in a.members}

    def participant(member: str) -> str:
        pid = ids("p", member)
        if pid not in seen:
            seen.add(pid)
            kind = actor_of_member.get(member)
            order.append((pid, f"{member} ({kind})" if kind else member))
        return pid

    used = [e.actor_instance for e in events[:max_events] if e.actor_instance]
    for a in design.actors:  # actor instances in design order
        for m in a.members:
            if m in used:
                participant(m)
    for m in used:
        participant(m)
    net = "net"
    shared = "shared"
    body: list[str] = []
    need_net = need_shared = False
    roles = {r.action: r for r in design.actions}
    for e in events[:max_events]:
        who = participant(e.actor_instance) if e.actor_instance else None
        step = f"{e.index}. {e.action}" if e.action else f"{e.index}. start"
        if e.action is None:
            body.append("    Note over __ALL__: " + esc(f"{step}: initial state", unquoted=True))
            continue
        env = (who is None) or (roles.get(e.action) is not None and roles[e.action].kind == "environment")
        for ch, msg in e.taken:
            need_net = True
            if env or who is None:
                body.append(f"    Note over {net}: {esc(f'{step}: lost from {ch}: {_compact_value(msg)}', unquoted=True)}")
            else:
                body.append(f"    {net}->>{who}: {esc(f'{step}: {ch} → {_compact_value(msg)}', unquoted=True)}")
        # A receiver that reads a channel without removing anything from it: the trace does not
        # say WHICH message was read, so draw a generic arrow and never guess a specific one.
        role = roles.get(e.action)
        taken_channels = {ch for ch, _ in e.taken}
        reads = [ch for ch in (role.receives if role is not None else []) if ch not in taken_channels]
        for ch in reads:
            need_net = True
            text = esc(f"{step}: reads a message from {ch}", unquoted=True)
            body.append(f"    {net}->>{who}: {text}" if who is not None else f"    Note over {net}: {text}")
        for ch, msg in e.sent:
            need_net = True
            src = who or net
            body.append(f"    {src}->>{net}: {esc(f'{step}: {ch} ← {_compact_value(msg)}', unquoted=True)}")
        if e.changes:
            text = "<br/>".join(esc(_change_text(c), unquoted=True) for c in e.changes[:6])
            if len(e.changes) > 6:
                text += f"<br/>… +{len(e.changes) - 6} more"
            if who is not None:
                body.append(f"    Note over {who}: {esc(step, unquoted=True)}<br/>{text}")
            else:
                need_shared = True
                body.append(f"    Note over {shared}: {esc(step, unquoted=True)}<br/>{text}")
        elif not e.sent and not e.taken and not reads:
            target = who or net
            need_net |= who is None
            body.append(f"    Note over {target}: {esc(step, unquoted=True)} (no visible change)")
    if len(events) > max_events:
        need_net = True
        body.append(f"    Note over {net}: … {len(events) - max_events} more steps")
    if back_to is not None:
        need_net = True
        body.append(f"    Note over {net}: {esc(f'then back to step {back_to}, repeating forever', unquoted=True)}")
    lines = ["sequenceDiagram"]
    for pid, label in order:
        lines.append(f"    participant {pid} as {esc(label, unquoted=True)}")
    if need_net:
        lines.append(f"    participant {net} as Network")
    if need_shared:
        lines.append(f"    participant {shared} as Shared state")
    if len(lines) == 1:
        lines.append(f"    participant {net} as Network")
    declared = [line.split()[1] for line in lines[1:]]
    span = declared[0] if len(declared) == 1 else f"{declared[0]},{declared[-1]}"
    return "\n".join(lines + [b.replace("__ALL__", span) for b in body])


def lifecycle_diagram(lc) -> str:
    """``stateDiagram-v2`` of one expression's values (from the reachable state graph)."""
    ids = IdMaker()
    lines = ["stateDiagram-v2"]
    for n in lc.nodes:
        lines.append(f'    state "{esc(parse_and_friendly(n, max_len=60))}" as {ids("v", n)}')
    for n in lc.initial:
        lines.append(f"    [*] --> {ids('v', n)}")
    non_loops = [e for e in lc.edges if e.source != e.target]
    shown = non_loops if non_loops else list(lc.edges)
    merged: dict[tuple[str, str], list[str]] = {}
    for e in shown:
        acts = merged.setdefault((e.source, e.target), [])
        for a in e.actions:
            if a not in acts:
                acts.append(a)
    for (src, dst), acts in merged.items():
        label = ", ".join(acts)
        lines.append(f"    {ids('v', src)} --> {ids('v', dst)}" + (f" : {esc(label, max_len=60, unquoted=True)}" if label else ""))
    if not lc.complete and lc.nodes:
        lines.append(f"    note right of {ids('v', lc.nodes[0])} : {esc('Incomplete: the state space was cut off; more values or moves may exist', unquoted=True)}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Refinement ("this complex model behaves like a simpler spec")
# ---------------------------------------------------------------------------

_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def mapping_diagram(ref, design=None) -> str:
    """Implementation variables (left) → mapping definitions → simple-spec variables (right).

    Same-name (implicit) substitutions are drawn as dashed arrows labelled "same name".
    With ``design`` the implementation variables are grouped by the participant that owns them.
    """
    ids = IdMaker()
    entries = [m for m in ref.mapping if m.kind == "variable"]
    impl_vars: list[str] = []
    for m in entries:
        for v in m.impl_variables:
            if v not in impl_vars:
                impl_vars.append(v)
    owner = {p.variable: p.owner for p in design.state} if design is not None else {}
    lines = ["flowchart LR"]
    lines.append(f'    subgraph grp_impl["{esc("Implementation: " + ref.impl_module)}"]')
    lines.append("        direction TB")
    groups: dict[str | None, list[str]] = {}
    for v in impl_vars:
        groups.setdefault(owner.get(v), []).append(v)
    for own in sorted(groups, key=lambda o: (o is not None, o or "")):
        if own is not None:
            lines.append(f'        subgraph {ids("own", own)}["{esc("per " + own)}"]')
        for v in groups[own]:
            lines.append(f'        {ids("iv", v)}["{esc(v)}"]:::impl')
        if own is not None:
            lines.append("        end")
    lines.append("    end")
    lines.append(f'    subgraph grp_abs["{esc("Simple spec: " + ref.abstract_module)}"]')
    lines.append("        direction TB")
    for m in entries:
        lines.append(f'        {ids("av", m.abstract_name)}[("{esc(m.abstract_name)}")]:::abstract')
    lines.append("    end")
    for m in entries:
        av = ids("av", m.abstract_name)
        if m.implicit:
            for v in m.impl_variables or [m.tla]:
                if v in impl_vars:
                    lines.append(f'    {ids("iv", v)} -.->|"same name"| {av}')
            continue
        label = m.tla if _IDENT_RE.fullmatch(m.tla.strip()) else "expression"
        if len(m.impl_variables) == 1 and m.impl_variables[0] == m.tla.strip():
            lines.append(f'    {ids("iv", m.tla.strip())} -->|"renamed"| {av}')
            continue
        mid = ids("map", m.abstract_name)
        lines.append(f'    {mid}{{{{"{esc(label, max_len=40)}"}}}}:::mapping')
        for v in m.impl_variables:
            lines.append(f"    {ids('iv', v)} --> {mid}")
        lines.append(f"    {mid} --> {av}")
    lines += [
        "    classDef impl fill:#fef3c7,stroke:#b45309,color:#78350f",
        "    classDef abstract fill:#dbeafe,stroke:#1d4ed8,stroke-width:2px,color:#1e3a8a",
        "    classDef mapping fill:#f5f3ff,stroke:#6d28d9,color:#4c1d95",
    ]
    return "\n".join(lines)


def correspondence_diagram(ref) -> str | None:
    """Implementation steps (left) → the simple-spec step each one performs (right);
    steps with no visible effect point to a grey "no visible effect" node.  Edge labels
    are the number of implementation transitions (when known)."""
    if not ref.correspondence:
        return None
    ids = IdMaker()
    lines = ["flowchart LR"]
    impl = list(dict.fromkeys(c.impl_action for c in ref.correspondence))
    abstract = list(dict.fromkeys(c.abstract_action for c in ref.correspondence if c.abstract_action))
    lines.append(f'    subgraph grp_impl["{esc("Implementation steps")}"]')
    lines.append("        direction TB")
    for a in impl:
        lines.append(f'        {ids("ia", a)}(["{esc(a)}"]):::impl')
    lines.append("    end")
    lines.append(f'    subgraph grp_abs["{esc("Simple-spec steps (" + ref.abstract_module + ")")}"]')
    lines.append("        direction TB")
    for a in abstract:
        lines.append(f'        {ids("aa", a)}(["{esc(a)}"]):::abstract')
    for a in ref.abstract_actions_never_matched:
        if a not in abstract:
            lines.append(f'        {ids("aa", a)}(["{esc(a + " ⚠ never")}"]):::never')
    lines.append("    end")
    if any(c.abstract_action is None for c in ref.correspondence):
        lines.append('    invisible["no visible effect<br/>(simple spec unchanged)"]:::invisible')
    for c in ref.correspondence:
        target = ids("aa", c.abstract_action) if c.abstract_action else "invisible"
        arrow = "-->" if c.abstract_action else "-.->"
        label = f"{c.count:,}" if c.count is not None else ""
        lines.append(f'    {ids("ia", c.impl_action)} {arrow}' + (f'|"{esc(label)}"|' if label else "") + f" {target}")
    lines += [
        "    classDef impl fill:#fef3c7,stroke:#b45309,color:#78350f",
        "    classDef abstract fill:#dbeafe,stroke:#1d4ed8,stroke-width:2px,color:#1e3a8a",
        "    classDef never fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d",
        "    classDef invisible fill:#f3f4f6,stroke:#9ca3af,stroke-dasharray:3 3,color:#6b7280",
    ]
    return "\n".join(lines)


def abstract_story_diagram(states, *, impl_actions: dict[int, str] | None = None, max_steps: int = 40) -> str | None:
    """What the simple spec sees of a run: only the steps that change its state, as a chain.
    Each box names the implementation step index where it happened (aligned with the
    implementation sequence diagram)."""
    if not states:
        return None
    lines = ["flowchart LR"]
    first = states[0]
    start = "<br/>".join(esc(f"{k} = {friendly_value(v, max_len=40)}") for k, v in sorted(first.values.items())[:6])
    lines.append(f'    a{first.index}["<b>Start</b><br/>{start}"]:::start')
    prev = f"a{first.index}"
    shown = 0
    for st in states[1:]:
        if not st.changed and not st.abstract_action:
            continue  # invisible to the simple spec
        shown += 1
        if shown > max_steps:
            lines.append('    more["…"]:::start')
            lines.append(f"    {prev} --> more")
            break
        body = "<br/>".join(esc(f"{k} = {friendly_value(st.values[k], max_len=40)}") for k in st.changed[:4] if k in st.values)
        impl = (impl_actions or {}).get(st.index)
        head = f"step {st.index}" + (f" ({esc(impl)})" if impl else "")
        nid = f"a{st.index}"
        lines.append(f'    {nid}["{head}<br/>{body}"]:::step')
        lines.append(f'    {prev} -->|"{esc(st.abstract_action or "?")}"| {nid}')
        prev = nid
    lines += [
        "    classDef start fill:#dcfce7,stroke:#15803d,color:#14532d",
        "    classDef step fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a",
    ]
    return "\n".join(lines)
