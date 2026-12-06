"""Per-state truth of the model's checked invariants, for the state-graph overlay.

One TLC exploration of the model (same behavior, constants and constraints as
:func:`tlaviz.tlc.state_graph`, flattened next-state relation) with one *probe*
per invariant ``Inv`` and per invariant antecedent ``A`` (see
:func:`tlaviz.english.implication_antecedent_formulas`)::

    TLAVIZ_Rule_i == IF (Inv) THEN UNCHANGED vars ELSE FALSE

A probe only adds self-loops, so the reachable states are the same as the
graph's (node ids are :func:`tlaviz.tlc.state_id` of the values, identical
across runs).  A state has a probe self-loop exactly when the predicate is TRUE
there; this is only conclusive for states TLC expanded, so results are given
only when the exploration finished (``available`` False otherwise, with the
reason in plain English).  Nothing is evaluated outside TLC.
"""

from __future__ import annotations

from typing import Any

from . import tlc as _tlc

RULE_PROBE = "TLAVIZ_Rule_"
IF_PROBE = "TLAVIZ_If_"


def _unavailable(reason: str, invariants: list[str]) -> dict[str, Any]:
    return {"available": False, "reason": reason, "rules": [{"name": n, "antecedents": []} for n in invariants]}


def rule_truth(
    spec_path: str, cfg_path: str | None = None, *, max_states: int = 2000, timeout: float | None = 120
) -> dict[str, Any]:
    """``{"available", "reason", "states", "evaluated": [node id], "rules": [{"name", "holds": [node id],
    "antecedents": [{"tla", "true": [node id]}]}]}``; ``evaluated`` = every state the rules were
    evaluated in (a rule is false in ``evaluated - holds``).  Rule order = cfg order."""
    from .review import _Ctx, _block, _english

    ctx = _Ctx(spec_path, cfg_path)
    invariants = ctx.invariants
    if not invariants:
        return _unavailable("This model does not check any rules (no INVARIANT in its configuration).", [])
    variables = ctx.variables()
    if ctx.flat is None or variables is None:
        return _unavailable("Per-state rule results are not available for this model (its steps could not be split up).", invariants)
    if ctx.has_action_constraint:
        return _unavailable("Per-state rule results are not available for models with an ACTION_CONSTRAINT.", invariants)

    eng = _english()
    probes: list[tuple[str, str]] = []
    rules: list[dict[str, Any]] = []
    for i, inv in enumerate(invariants):
        probes.append((f"{RULE_PROBE}{i}", inv))
        ants: list[dict[str, Any]] = []
        if eng is not None and ctx.ir is not None:
            try:
                formulas = eng.implication_antecedent_formulas(ctx.ir, inv)
            except Exception:  # noqa: BLE001 - optional detail
                formulas = []
            for j, (tla, closed) in enumerate(formulas):
                if closed is None:
                    continue
                probes.append((f"{IF_PROBE}{i}_{j}", closed))
                ants.append({"probe": f"{IF_PROBE}{i}_{j}", "tla": tla})
        rules.append({"name": inv, "probe": f"{RULE_PROBE}{i}", "antecedents": ants})

    unchanged = "UNCHANGED <<" + ", ".join(variables) + ">>"
    body = f'TLAVIZ_Limit == TLAVIZ_TLC!TLCGet("distinct") <= {int(max_states)}\n' + ctx.flat.defs
    for name, pred in probes:
        body += f"{name} ==\n IF\n{_block(pred)}\n THEN {unchanged} ELSE FALSE\n"
    body += "TLAVIZ_RuleNext ==\n  \\/ " + _tlc.FLAT_NEXT + "\n" + "".join(f"  \\/ {n}\n" for n, _ in probes)
    defs, cfg_lines = ctx.flat.behavior("TLAVIZ_RuleNext")
    cfg_text = _tlc._wrapper_cfg(ctx.sections, keep_behavior=False, extra=cfg_lines + "CONSTRAINT TLAVIZ_Limit\n")
    result, dot = _tlc._run_wrapper(ctx.spec, body + defs, cfg_text, timeout=timeout)
    nodes, edges, closed = _tlc.parse_dot(dot)
    distinct = result.stats.distinct
    if result.status != "ok":
        why = result.summary or result.status.replace("_", " ")
        return _unavailable(f"The model checker could not evaluate the rules on every state: {why}", invariants)
    if not (closed and distinct is not None and distinct <= max_states and distinct == len(nodes)):
        return _unavailable(
            f"The model has more than {max_states} states, so the rules were not evaluated on every state.", invariants
        )
    true_in: dict[str, list[str]] = {name: [] for name, _ in probes}
    for e in edges:
        if e.source == e.target and e.action in true_in:
            true_in[e.action].append(e.source)
    out = []
    for r in rules:
        out.append(
            {
                "name": r["name"],
                "holds": sorted(set(true_in[r["probe"]])),
                "antecedents": [{"tla": a["tla"], "true": sorted(set(true_in[a["probe"]]))} for a in r["antecedents"]],
            }
        )
    return {"available": True, "reason": "", "states": len(nodes), "evaluated": sorted(n.id for n in nodes), "rules": out}
