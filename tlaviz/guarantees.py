"""What is established about the system, and how strongly (pure aggregation).

Public API (see docs/architecture.md, "Guarantees")::

    guarantees(spec, reports, *, proofs=None) -> GuaranteeReport

``reports`` maps each cfg file of the spec (path relative to the root module's
folder) to its latest full review (:class:`ReviewReport`), a plain
:class:`TLCResult`, or None (not run).  Nothing here runs TLC or tlapm and
nothing is marked *proved* from static analysis: only tlapm statuses in
``proofs`` count.

Strength of a rule: ``broken`` if any model found a violation; else ``proved``
when (a) a fully proved theorem ``S => []Rule`` (``S => Rule`` for temporal
rules) about a checked specification S exists, or (b) a fully proved
``S => []IndInv`` (theorem or proof step) exists and Rule is IndInv or one of
its top-level conjuncts (by name, through zero-argument definitions); else
``checked`` when some model explored every reachable state without a
violation; else ``partial``; else ``unchecked``.
"""

from __future__ import annotations

import dataclasses
import os
import re
import xml.etree.ElementTree as ET

from . import ir
from .analyze import analysis_context
from .cfg import read_cfg
from .english import _noun, _set_items, explain_definition, model_scope
from .ir import ModelConfig, SpecIR
from .results import TLCResult
from .review_types import (
    STRENGTH_BROKEN,
    STRENGTH_CHECKED,
    STRENGTH_ORDER,
    STRENGTH_PARTIAL,
    STRENGTH_PROVED,
    STRENGTH_UNCHECKED,
    Evidence,
    Guarantee,
    GuaranteeReport,
    NonGuarantee,
    ProofReport,
    ProofStep,
    ReviewReport,
    Weakness,
)
from .sany import first_child, operands, operator_ref, ref_uid

_VIOLATED = {"invariant_violated", "property_violated"}
_STOPPED_EARLY = {"timeout", "cancelled", "deadlock", "invariant_violated", "property_violated"}


def _tlc(report) -> TLCResult | None:
    if isinstance(report, ReviewReport):
        return report.tlc
    if isinstance(report, TLCResult):
        return report
    return None


def _model_name(cfg: str) -> str:
    return os.path.splitext(os.path.basename(cfg))[0]


def _names(items: list[str]) -> str:
    if len(items) <= 1:
        return "".join(items)
    return ", ".join(items[:-1]) + " and " + items[-1]


# --------------------------------------------------------------------------
# Proof evidence
# --------------------------------------------------------------------------


def _top_conjunct_names(spec: SpecIR, name: str, depth: int = 0) -> set[str]:
    """Names of zero-argument definitions that are top-level conjuncts of ``name`` (transitively)."""
    ctx = analysis_context(spec)
    if ctx is None or depth > 16:
        return set()
    an = ctx.analyzer
    uid = ctx.uid_of(name)
    body = an.tree.body(uid) if uid is not None else None
    out: set[str] = set()

    def walk(e: ET.Element) -> None:
        if e.tag == "LabelNode":
            b = first_child(e.find("body"))
            if b is not None:
                walk(b)
            return
        if an.appl_builtin(e) in ("\\land", "$ConjList"):
            for x in operands(e):
                walk(x)
            return
        ref = operator_ref(e) if e.tag == "OpApplNode" else None
        if ref is not None and ref.tag == "UserDefinedOpKindRef" and not operands(e) and not an.is_std(ref_uid(ref)):
            n = an.tree.name(ref_uid(ref)) or ""
            if n and n not in out:
                out.add(n)
                out.update(_top_conjunct_names(spec, n, depth + 1))

    if body is not None:
        walk(body)
    return out


def _walk_steps(p: ProofStep | None):
    if p is None:
        return
    yield p
    for c in p.children:
        yield from _walk_steps(c)


_ALWAYS_RE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=>\s*\[\]\s*([A-Za-z_][A-Za-z0-9_]*)\s*$")
_IMPLIES_RE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=>\s*([A-Za-z_][A-Za-z0-9_]*)\s*$")


def _proved_facts(proofs: list[ProofReport], checked_specs: set[str]) -> list[tuple[str, str, str, bool]]:
    """(rule-or-invariant name, source, how, always) for every fully proved S => []P / S => P with S checked."""
    out = []
    for rep in proofs:
        for t in rep.theorems:
            if t.status == "proved" and t.statement is not None:
                stmt = " ".join(t.statement.tla.split())
                m = _ALWAYS_RE.match(stmt) or _IMPLIES_RE.match(stmt)
                if m and m.group(1) in checked_specs:
                    out.append((m.group(2), f"{rep.module}.{t.name or t.kind}", f"theorem {t.name or t.kind}",
                                bool(_ALWAYS_RE.match(stmt))))
            for st in _walk_steps(t.proof):
                if st.statement is None or st.status != "proved" or st is t.proof:
                    continue
                m = _ALWAYS_RE.match(" ".join(st.statement.tla.split()))
                if m and m.group(1) in checked_specs:
                    out.append((m.group(2), f"{rep.module}.{t.name or t.kind}",
                                f"step {st.label} of theorem {t.name or t.kind}", True))
    return out


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------


def setup_sizes(model) -> str:
    """One line with the sizes of a setup: constants assigned a set ("Groups g1, g2") or a number ("MaxSeq 4").
    Single model values (NoValue = noValue), strings and `<-` replacements are left out."""
    parts = []
    for name, value in model.constants.items():
        v = " ".join(value.split())
        if v.startswith("{") and v.endswith("}"):
            inner = v[1:-1].strip()
            parts.append(f"{name} {inner}" if inner else f"{name} (none)")
        elif re.fullmatch(r"-?\d+", v):
            parts.append(f"{name} {v}")
    return " · ".join(parts)


def guarantees(spec: SpecIR, reports: dict, *, proofs: list[ProofReport] | None = None) -> GuaranteeReport:
    """Aggregate model-check and proof results into per-rule guarantees (see module docstring)."""
    from .refinement import refinements
    from .review_static import invariant_candidates

    root = spec.modules.get(spec.root)
    folder = os.path.dirname(root.path) if root is not None and root.path else "."
    ctx = analysis_context(spec)
    defs = {d.name: d for m in spec.modules.values() for d in m.definitions}
    models = sorted(reports)
    cfgs: dict[str, ModelConfig | None] = {}
    for c in models:
        path = c if os.path.isabs(c) else os.path.join(folder, c)
        try:
            cfgs[c] = read_cfg(path)[0]
        except OSError:
            cfgs[c] = None

    # ---- rules -------------------------------------------------------------------------
    kinds: dict[str, str] = {}
    refs = refinements(spec)
    claim_names = {n for r in refs for n in r.claim_definitions}

    def kind_of(name: str, listed_as: str | None) -> str:
        d = defs.get(name)
        if name in claim_names:
            return "refinement"
        if d is not None and ir.ROLE_TYPE_INVARIANT in d.roles:
            return "type"
        if listed_as == "property" or (d is not None and d.level == ir.Level.TEMPORAL):
            return "property"
        return "invariant"

    for c in models:
        cfg = cfgs[c]
        if cfg is None:
            continue
        for n in cfg.invariants:
            if n in defs:
                kinds.setdefault(n, kind_of(n, "invariant"))
        for n in cfg.properties:
            if n in defs:
                kinds.setdefault(n, kind_of(n, "property"))
    candidates = invariant_candidates(spec)
    for n in candidates:
        kinds.setdefault(n, "invariant")
    for n in sorted(claim_names):
        if n in defs:
            kinds.setdefault(n, "refinement")
    for d in defs.values():
        if ir.ROLE_TYPE_INVARIANT in d.roles:
            kinds.setdefault(d.name, "type")

    # ---- proofs --------------------------------------------------------------------------
    checked_specs = {cfg.specification for cfg in cfgs.values() if cfg is not None and cfg.specification}
    if not checked_specs:
        checked_specs = {d.name for d in defs.values() if ir.ROLE_SPEC in d.roles}
    facts = _proved_facts(proofs or [], checked_specs)
    proof_summary = {rep.module: rep.tlapm_summary for rep in (proofs or [])}

    def proof_evidence(name: str, temporal: bool) -> list[Evidence]:
        out = []
        for inv, source, how, always in facts:
            if not temporal and not always:
                continue
            if temporal and always:
                continue
            module = source.split(".")[0]
            detail = proof_summary.get(module) or "proved by the TLAPS proof checker"
            if inv == name:
                out.append(Evidence("proof", source, detail, via=f"{how} states it"))
            elif not temporal and name in _top_conjunct_names(spec, inv):
                out.append(Evidence("proof", source, detail, via=f"{inv} includes {name} ({how} proves {inv})"))
        return out

    # ---- per-rule evidence ------------------------------------------------------------------
    scopes: dict[str, list] = {}
    sizes: dict[str, str] = {}
    for c in models:
        if cfgs[c] is not None:
            scopes[c] = model_scope(dataclasses.replace(spec, model=cfgs[c]))
            sizes[c] = setup_sizes(cfgs[c])
    result = GuaranteeReport(models=models)
    for name in sorted(kinds):
        kind = kinds[name]
        d = defs.get(name)
        g = Guarantee(name=name, kind=kind, statement=explain_definition(spec, name) if d else None,
                      strength=STRENGTH_UNCHECKED, headline="",
                      reads=sorted(set(d.vars_read) | set(d.vars_primed)) if d else [],
                      doc=d.doc if d else None)
        row: dict[str, str] = {}
        complete: list[tuple[str, int]] = []
        broken: list[str] = []
        partial = False
        not_run_listed = False
        for c in models:
            cfg = cfgs[c]
            listed = cfg is not None and (name in cfg.invariants or name in cfg.properties)
            if not listed:
                row[c] = "not_listed"
                g.evidence.append(Evidence("not_listed", c, "this model does not check it"))
                continue
            tlc = _tlc(reports.get(c))
            if tlc is None or tlc.status in ("error", "parse_error", "assumption_failed"):
                row[c] = STRENGTH_UNCHECKED
                not_run_listed = True
                detail = "this model has not been run yet" if tlc is None else \
                    f"the run failed ({tlc.status}), so it checked nothing"
                g.evidence.append(Evidence("not_run", c, detail))
                continue
            states = tlc.stats.distinct
            if tlc.status in _VIOLATED and tlc.violated == name:
                row[c] = STRENGTH_BROKEN
                broken.append(c)
                n = len([s for s in tlc.trace if getattr(s, "kind", "state") == "state"])
                if n == 0 and "initial state" in (tlc.summary or ""):
                    detail = "broken right at the start: the very first state already breaks it"
                elif n <= 1:
                    detail = "broken right at the start: the very first state already breaks it" if n == 1 else \
                        "broken (the model checker printed no example run)"
                else:
                    detail = f"broken after {n - 1} step{'s' if n - 1 != 1 else ''} from the start"
                g.evidence.append(Evidence("violation", c, detail, states=states, scope=scopes.get(c, []),
                                           sizes=sizes.get(c, "")))
                continue
            if tlc.status == "ok":
                row[c] = STRENGTH_CHECKED
                complete.append((c, states or 0))
                g.evidence.append(Evidence("model_check", c, f"true in all {states:,} reachable states"
                                           if states is not None else "true in every reachable state",
                                           states=states, scope=scopes.get(c, []), sizes=sizes.get(c, "")))
                continue
            row[c] = STRENGTH_PARTIAL
            partial = True
            why = {"timeout": "the run timed out", "cancelled": "the run was cancelled",
                   "deadlock": "the run stopped at a stuck state"}.get(tlc.status)
            if why is None and tlc.status in _VIOLATED:
                why = f"the run stopped at a violation of {tlc.violated or 'another rule'}"
            why = why or f"the run did not finish ({tlc.status})"
            g.evidence.append(Evidence("partial_check", c,
                                       f"no violation in the {states:,} states explored, but {why}"
                                       if states is not None else f"{why}; nothing is guaranteed",
                                       states=states, scope=scopes.get(c, []), sizes=sizes.get(c, "")))
        pev = proof_evidence(name, kind in ("property", "refinement"))
        g.evidence = pev + g.evidence
        if broken:
            g.strength = STRENGTH_BROKEN
            g.headline = "Broken in " + _names([_model_name(c) for c in broken])
        elif pev:
            g.strength = STRENGTH_PROVED
            via = pev[0].via or ""
            th = pev[0].source.split(".", 1)[1]
            g.headline = (f"Proved for every size (theorem {th})" if via.endswith("states it")
                          else f"Proved for every size (as part of {via.split(' includes ')[0]}, theorem {th})")
        elif complete:
            g.strength = STRENGTH_CHECKED
            largest = max(s for _c, s in complete)
            if len(models) == 1:
                g.headline = f"Checked in every state of the model ({largest:,} states)"
            else:
                g.headline = (f"Checked in every state of {len(complete)} of {len(models)} models "
                              f"(largest: {largest:,} states)")
        elif partial:
            g.strength = STRENGTH_PARTIAL
            g.headline = "Partially checked — the model checker did not finish"
        else:
            g.strength = STRENGTH_UNCHECKED
            g.headline = ("Not checked yet — the models that list it have not been run" if not_run_listed
                          else "Not checked by any model")
        result.matrix[name] = {c: row[c] for c in models}
        g.weaknesses = _weaknesses(spec, name, g, reports, defs)
        result.guarantees.append(g)
    order = {s: i for i, s in enumerate(STRENGTH_ORDER)}
    result.guarantees.sort(key=lambda g: (order.get(g.strength, 99), g.name))
    result.not_guaranteed = _not_guaranteed(spec, result, reports, cfgs, candidates, defs, ctx)
    return result


def _weaknesses(spec: SpecIR, name: str, g: Guarantee, reports: dict, defs: dict) -> list[Weakness]:
    out: list[Weakness] = []
    reads = set(g.reads)
    seen: set[tuple] = set()
    for c in sorted(reports):
        rep = reports[c]
        if not isinstance(rep, ReviewReport):
            continue
        model = _model_name(c)
        for v in rep.vacuity:
            if v.invariant != name:
                continue
            a = " ".join(v.antecedent_tla.split())
            if v.reachable is False:
                key = ("vacuous", a)
                if key not in seen:
                    seen.add(key)
                    out.append(Weakness("vacuous", f"The condition `{a}` of this rule never holds in {model}, so the "
                                                   "rule is never really tested there."))
            elif v.reachable and v.states_true is not None and v.states_total and \
                    v.states_true * 100 < v.states_total:
                key = ("rarely", a, model)
                if key not in seen:
                    seen.add(key)
                    out.append(Weakness("rarely_applies", f"The condition `{a}` of this rule holds in only "
                                                          f"{v.states_true:,} of {v.states_total:,} states of {model}."))
        for ind in rep.inductiveness:
            if ind.invariant == name and ind.inductive is False:
                key = ("not_inductive", model)
                if key not in seen:
                    seen.add(key)
                    out.append(Weakness("not_inductive",
                                        f"On its own it is not inductive in {model}: a state that satisfies it but "
                                        "cannot be reached can step to one that breaks it. That is normal for many "
                                        "rules; a proof needs a stronger invariant."))
        for mu in rep.mutations:
            if mu.kind != "drop_guard" or mu.caught is not False:
                continue
            d = defs.get(mu.action)
            if d is None or not (set(d.vars_primed) & reads):
                continue
            key = ("guard", mu.action, mu.tla)
            if key in seen:
                continue
            seen.add(key)
            out.append(Weakness("unprotected_guard",
                                f"{mu.description.text} - this changes what {{{{action:{mu.action}}}}} writes to "
                                f"state this rule reads, yet no check in {model} noticed."))
    return out


def _not_guaranteed(spec: SpecIR, result: GuaranteeReport, reports: dict, cfgs: dict, candidates: list[str],
                    defs: dict, ctx) -> list[NonGuarantee]:
    out: list[NonGuarantee] = []
    strong = [g for g in result.guarantees if g.strength in (STRENGTH_PROVED, STRENGTH_CHECKED) and g.kind != "type"]
    covered = {v for g in strong for v in g.reads}
    from .english import _visible_modules

    visible = _visible_modules(spec)
    for m in spec.modules.values():
        if m.name not in visible:
            continue
        for v in m.variables:
            if v.name in covered:
                continue
            why = [_weak_reader(g) for g in result.guarantees if v.name in g.reads]
            if why:
                text = (f"No passing check covers the value of {{{{var:{v.name}}}}}: {'; '.join(why)}. A wrong "
                        "value there could go unnoticed.")
            else:
                text = f"No rule looks at {{{{var:{v.name}}}}}: a wrong value there would go unnoticed."
            out.append(NonGuarantee("unchecked_state", text, [v.name]))
    seen: set[tuple] = set()
    for c in sorted(reports):
        rep = reports[c]
        if not isinstance(rep, ReviewReport):
            continue
        for mu in rep.mutations:
            if mu.caught is not False:
                continue
            key = (mu.kind, mu.action, mu.tla)
            if key in seen:
                continue
            seen.add(key)
            if mu.kind == "drop_guard":
                out.append(NonGuarantee("unprotected_guard",
                                        f"{mu.description.text}: no check notices ({_model_name(c)}).", [mu.action]))
            elif mu.kind == "drop_action":
                out.append(NonGuarantee("unnoticed_step",
                                        f"Removing the step {{{{action:{mu.action}}}}} entirely is not noticed by any "
                                        f"check ({_model_name(c)}).", [mu.action]))
    live = [g for g in result.guarantees if g.kind == "property" and g.strength in (STRENGTH_PROVED, STRENGTH_CHECKED)
            and ctx is not None and ctx.uid_of(g.name) is not None
            and _has_liveness(ctx, ctx.uid_of(g.name))]
    if not live:
        out.append(NonGuarantee("no_liveness", "Nothing checks that anything eventually happens: a system that "
                                               "simply stops would pass every check."))
    for n in candidates:
        out.append(NonGuarantee("unchecked_rule", f"{{{{def:{n}}}}} is defined but no model checks it.", [n],
                                f"unchecked-invariant:{n}"))
    # scope: constants that every run model keeps at one element
    sizes: dict[str, list[tuple[int, list[str]]]] = {}
    for c, cfg in sorted(cfgs.items()):
        if cfg is None or _tlc(reports.get(c)) is None:
            continue
        for k, v in cfg.constants.items():
            items = _set_items(v)
            if items is not None:
                sizes.setdefault(k, []).append((len(items), items))
    for k in sorted(sizes):
        if all(n <= 1 for n, _i in sizes[k]):
            ex = next((i for n, i in sizes[k] if i), [])
            what = f"1 {_noun(k, 1)} ({ex[0]})" if ex else f"no {_noun(k, 2)}"
            out.append(NonGuarantee("scope", f"Every model that was run uses only {what}: behaviors that need more "
                                             f"of {{{{const:{k}}}}} are not covered.", [k]))
    return out


def _weak_reader(g: Guarantee) -> str:
    status = {STRENGTH_BROKEN: "is broken", STRENGTH_PARTIAL: "was only partly checked",
              STRENGTH_UNCHECKED: "is not checked"}.get(g.strength)
    parts = (["only checks its data shape"] if g.kind == "type" else []) + ([status] if status else [])
    return f"{{{{def:{g.name}}}}} {' and '.join(parts)}"


def _has_liveness(ctx, uid: int) -> bool:
    from .review_static import _contains_builtin

    return _contains_builtin(ctx.analyzer, uid, {"<>", "~>"})
