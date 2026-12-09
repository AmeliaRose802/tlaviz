"""Static (no TLC) trust findings for reviewing a spec.

Every finding is a deterministic fact about the spec / configuration, phrased
for a reader who does not know TLA+.  The ``detail`` explains why it matters.
Findings are sorted by severity (error, warning, info, ok), category and id.

Heuristics are deliberately conservative and documented next to each check:

* *Defined but never checked*: a zero-argument, state-level definition whose
  body is a boolean formula (its top operator is a comparison, membership,
  ``/\\``, ``\\/``, ``~``, ``=>``, a quantifier, ...), which is not named in the
  configuration, not used by any other definition, and is not the initial
  predicate.  Temporal (``[]``/``<>``) definitions of the same shape that are
  not the spec / fairness are reported as unchecked properties.  When another
  ``.cfg`` file in the same folder names it, the severity is lowered and that
  file is mentioned.
* *Action never wired into the model*: an action-level definition that
  changes variables, is not part of the next-state relation, and is not used
  by any other definition.
"""

from __future__ import annotations

import glob
import os
import re

from . import ir
from .analyze import analysis_context
from .cfg import read_cfg
from .ir import SpecIR
from .review_types import Finding

_SEVERITY_ORDER = {"error": 0, "warning": 1, "info": 2, "ok": 3}

_BOOLEAN_TOPS = {
    "=", "/=", "<", ">", "\\leq", "\\geq", "\\in", "\\notin", "\\subseteq", "\\land", "\\lor", "$ConjList",
    "$DisjList", "\\lnot", "=>", "\\equiv", "$BoundedForall", "$UnboundedForall", "$BoundedExists",
    "$UnboundedExists", "TRUE", "FALSE", "[]", "<>", "~>", "$WF", "$SF", "IsFiniteSet",
}
_LIVENESS_OPS = {"<>", "~>", "$WF", "$SF"}


def _names(items: list[str]) -> str:
    items = list(items)
    if len(items) <= 1:
        return "".join(items)
    return ", ".join(items[:-1]) + " and " + items[-1]


def _plural(n: int, word: str) -> str:
    return f"{n} {word}" + ("" if n == 1 else "s")


def _other_cfg_mentions(spec: SpecIR, defined: set[str], constants: set[str]) -> dict[str, list[str]]:
    """Definition name -> other .cfg files (same folder) listing it as invariant/property.

    Only configurations that *fit this spec* are considered: every definition
    they name exists here and every constant they assign is declared here.
    """
    root = spec.modules.get(spec.root)
    if root is None or not root.path:
        return {}
    folder = os.path.dirname(root.path)
    own = os.path.abspath(spec.model.path) if spec.model is not None and spec.model.path else None
    out: dict[str, list[str]] = {}
    for path in sorted(glob.glob(os.path.join(folder, "*.cfg"))):
        if own is not None and os.path.abspath(path) == own:
            continue
        try:
            cfg, _ = read_cfg(path)
        except OSError:
            continue
        named = [cfg.init, cfg.next, cfg.specification] + cfg.invariants + cfg.properties + cfg.constraints
        if any(n and n not in defined for n in named):
            continue
        # `=` assigns declared constants; `<-` may also replace a definition (e.g. a finite stand-in for TLC).
        if any(c not in constants for c in cfg.constants):
            continue
        if any(c not in constants and c not in defined for c in cfg.overrides):
            continue
        for n in cfg.invariants + cfg.properties:
            out.setdefault(n, [])
            base = os.path.basename(path)
            if base not in out[n]:
                out[n].append(base)
    return out


def _top_builtin(an, uid: int) -> str | None:
    body = an.tree.body(uid)
    while body is not None and body.tag in ("LabelNode", "LetInNode"):
        from .sany import first_child

        body = first_child(body.find("body"))
    if body is None:
        return None
    name = an.appl_builtin(body)
    if name is None and body.tag == "OpApplNode":
        from .sany import operator_ref, ref_uid

        ref = operator_ref(body)
        if ref is not None and ref.tag == "UserDefinedOpKindRef" and an.is_std(ref_uid(ref)):
            name = an.tree.name(ref_uid(ref))  # e.g. Naturals' "<", "\\leq", IsFiniteSet
    return name


def _contains_builtin(an, uid: int, names: set[str], seen: set[int] | None = None) -> bool:
    """Does the body of ``uid`` (or a user definition it uses) apply one of ``names``?"""
    from .sany import ref_uid

    seen = seen if seen is not None else set()
    if uid in seen:
        return False
    seen.add(uid)
    body = an.tree.body(uid)
    if body is None:
        return False
    for n in body.iter("BuiltInKindRef"):
        if an.builtin_name(n) in names:
            return True
    for n in body.iter("UserDefinedOpKindRef"):
        u = ref_uid(n)
        if u is not None and not an.is_std(u) and _contains_builtin(an, u, names, seen):
            return True
    return False


def invariant_candidates(spec: SpecIR) -> list[str]:
    """State-level true/false definitions that are not checked and not used by anything.

    Exactly the subjects of the ``unchecked-invariant:*`` findings (also when they
    are folded into ``no-invariants``).  Sorted by name.
    """
    names: set[str] = set()
    for fd in static_findings(spec, proofs=[]):
        if fd.id.startswith("unchecked-invariant:"):
            names.add(fd.id.split(":", 1)[1])
        elif fd.id == "no-invariants":
            names |= set(fd.subjects)
    return sorted(names)


def static_findings(spec: SpecIR, *, proofs: list | None = None, proof_specs: dict | None = None) -> list[Finding]:
    """Deterministic review findings for ``spec`` (see module docstring).

    ``proofs``: TLAPS proof reports to check (see :mod:`tlaviz.proofs`); ``None``
    discovers them with :func:`tlaviz.proofs.proofs_for`, ``[]`` skips proofs.
    """
    f: list[Finding] = []
    model = spec.model

    # ---- analysis problems ------------------------------------------------------
    errors = [d for d in spec.diagnostics if d.severity == "error"]
    if not spec.ok or errors:
        f.append(Finding(
            id="spec-errors",
            severity="error",
            category="analysis",
            title="The spec has errors and cannot be checked",
            detail="The TLA+ tools reported " + _plural(len(errors), "error")
            + ". Until they are fixed, nothing in this spec has been verified, whatever anyone claims. "
            + " ".join(f"({d.file or '?'}:{d.line or '?'}) {d.message.splitlines()[0]}" for d in errors[:5]),
            evidence={"errors": [d.message for d in errors]},
        ))
    for d in spec.diagnostics:
        if d.source == "tlaviz" and "named in the config" in d.message:
            name = d.message.split("'")[1] if "'" in d.message else d.message
            f.append(Finding(
                id=f"cfg-unknown-name:{name}",
                severity="error",
                category="model",
                title=f"The configuration refers to `{name}`, which the spec does not define",
                detail="The model checker will refuse to run (or check something else than intended). "
                + d.message,
                subjects=[name],
            ))
    ctx = analysis_context(spec) if spec.ok or spec.modules.get(spec.root) else None
    defs = [d for m in spec.modules.values() for d in m.definitions]
    by_name = {}
    for d in defs:
        by_name.setdefault(d.name, d)

    # ---- configuration ------------------------------------------------------------
    if model is None:
        f.append(Finding(
            id="no-config",
            severity="error",
            category="model",
            title="There is no model configuration, so nothing can be checked",
            detail="TLC needs a .cfg file next to the spec that says which behavior to explore (SPECIFICATION "
            "or INIT/NEXT), the values of the constants, and which invariants/properties to check. "
            "Without it, any claim that \"all invariants pass\" cannot have come from this spec.",
        ))
    else:
        invs = list(model.invariants)
        type_invs = [n for n in invs if n in by_name and ir.ROLE_TYPE_INVARIANT in by_name[n].roles]
        if invs and len(type_invs) == len(invs):
            f.append(Finding(
                id="only-type-invariant",
                severity="warning",
                category="invariants",
                title="Only the type check is verified",
                detail=f"The only invariant checked is {_names(['{{def:%s}}' % n for n in invs])}, which only says "
                "what kind of values each variable holds. No rule about the behavior of the design is checked.",
                subjects=invs,
            ))
        if not model.properties:
            f.append(Finding(
                id="no-temporal-properties",
                severity="info",
                category="liveness",
                title="Only checks that nothing bad happens, not that anything good eventually happens",
                detail="No PROPERTY is listed, so progress (e.g. \"every request is eventually answered\") is not "
                "checked. A model where nothing ever happens can still pass all invariants.",
            ))
        if not model.check_deadlock:
            f.append(Finding(
                id="deadlock-unchecked",
                severity="warning",
                category="model",
                title="Stuck states are not reported",
                detail="CHECK_DEADLOCK is FALSE: if the system can reach a state where no action is possible, "
                "the model checker will not complain.",
            ))
        if ctx is not None:
            an = ctx.analyzer
            spec_uid = ctx.uid_of(model.specification) if model.specification else None
            has_fair = spec_uid is not None and _contains_builtin(an, spec_uid, {"$WF", "$SF"})
            live = []
            for n in model.properties:
                u = ctx.uid_of(n)
                if u is not None and _contains_builtin(an, u, {"<>", "~>"}):
                    live.append(n)
            if live and not has_fair:
                f.append(Finding(
                    id="liveness-without-fairness",
                    severity="warning",
                    category="liveness",
                    title="Progress properties are checked without any fairness assumption",
                    detail=f"{_names(['{{def:%s}}' % n for n in live])} {'requires' if len(live) == 1 else 'require'} something to eventually happen, "
                    "but the specification never says that enabled actions must eventually be taken, so the "
                    "system is allowed to just stop. Such properties usually fail for that reason alone (or "
                    "pass only for an unrelated reason).",
                    subjects=live,
                ))
        # tiny scopes
        from .english import _noun, _set_items

        for c, v in model.constants.items():
            items = _set_items(v)
            if items is None or len(items) > 1:
                continue
            if not items:
                f.append(Finding(
                    id=f"empty-scope:{c}",
                    severity="info",
                    category="model",
                    title=f"{c} is empty in this model",
                    detail=f"{{{{const:{c}}}}} = `{{}}`: everything that depends on having at least one element "
                    "of it is not explored.",
                    subjects=[c],
                ))
                continue
            noun = _noun(c, 1)
            f.append(Finding(
                id=f"tiny-scope:{c}",
                severity="info",
                category="model",
                title=f"Checked with only 1 {noun} ({items[0]})",
                detail=f"{{{{const:{c}}}}} = `{v}`. Behaviors that need two or more different elements of "
                f"{{{{const:{c}}}}} (e.g. interactions between them) are not covered by this run.",
                subjects=[c],
                evidence={"value": v},
            ))

    if ctx is None:
        if model is not None and not model.invariants:
            f.append(Finding(
                id="no-invariants",
                severity="error",
                category="invariants",
                title="No invariants are checked by this configuration",
                detail="The configuration lists no INVARIANT, so it does not verify any safety rule of the design.",
            ))
        return _sorted(f)
    an = ctx.analyzer

    # ---- usage maps -----------------------------------------------------------------
    used: set[str] = set()
    for d in defs:
        for c in d.calls:
            if c != d.name:
                used.add(c)
    cfg_names: set[str] = set()
    if model is not None:
        cfg_names |= {model.init or "", model.next or "", model.specification or ""}
        cfg_names |= set(model.invariants) | set(model.properties) | set(model.constraints)
        cfg_names |= set(model.action_constraints)
        cfg_names |= {model.symmetry or "", model.view or "", model.alias or "", model.postcondition or ""}
        cfg_names |= {v.split()[-1] for v in model.overrides.values()}
    visible = {spec.root}
    todo = [spec.root]
    while todo:
        m = spec.modules.get(todo.pop())
        if m is None:
            continue
        for e in m.extends:
            if e not in visible and e in spec.modules:
                visible.add(e)
                todo.append(e)
    others = _other_cfg_mentions(
        spec,
        {d.name for m in spec.modules.values() if m.name in visible for d in m.definitions},
        {c.name for m in spec.modules.values() if m.name in visible for c in m.constants},
    )

    # ---- constants without a value --------------------------------------------------------
    if model is not None:
        for m in spec.modules.values():
            if m.name not in visible:
                continue
            for c in m.constants:
                if c.name not in model.constants and c.name not in model.overrides:
                    f.append(Finding(
                        id=f"constant-unassigned:{c.name}",
                        severity="error",
                        category="model",
                        title=f"{c.name} has no value in the configuration",
                        detail=f"{{{{const:{c.name}}}}} is declared by the spec but the configuration does not give it "
                        "a value, so the model checker cannot run this model.",
                        subjects=[c.name],
                    ))

    # ---- defined but never checked -------------------------------------------------------
    # (skipped without a configuration: "no-config" already says nothing is checked;
    # folded into "no-invariants" when the configuration checks no invariant at all)
    folded: list[tuple[str, list[str]]] = []
    for m in spec.modules.values():
        if m.name not in visible or model is None:
            continue
        for d in m.definitions:
            if d.params or d.local or d.name in cfg_names or d.name in used:
                continue
            roles = set(d.roles)
            if roles & {ir.ROLE_INIT, ir.ROLE_NEXT, ir.ROLE_SPEC, ir.ROLE_FAIRNESS, ir.ROLE_VARS_TUPLE,
                        ir.ROLE_ACTION, ir.ROLE_ACTION_GROUP, ir.ROLE_ACTION_FRAGMENT}:
                continue
            uid = ctx.uid_of(d.name)
            if uid is None or _top_builtin(an, uid) not in _BOOLEAN_TOPS:
                continue
            elsewhere = others.get(d.name, [])
            kind = "another configuration" if len(elsewhere) == 1 else "other configurations"
            where = (f" It is listed in {_names(elsewhere)} ({kind} in the same folder), so it may be checked "
                     "by a different run - but not by this one.") if elsewhere else ""
            if d.level == ir.Level.STATE and model is not None and not model.invariants:
                folded.append((d.name, elsewhere))
            elif d.level == ir.Level.STATE:
                # Static analysis cannot tell a rule (should always hold) from a condition
                # (e.g. "everything is done"); review.py tests these with TLC.
                f.append(Finding(
                    id=f"unchecked-invariant:{d.name}",
                    severity="info" if elsewhere else "warning",
                    category="invariants",
                    title=f"{d.name} is defined but never used or checked",
                    detail=f"{{{{def:{d.name}}}}} is a true/false condition on the state that is not listed as an "
                    "INVARIANT and that nothing else uses. If it is meant to be a rule of the design, it is not "
                    "being checked." + where,
                    subjects=[d.name],
                    evidence={"other_configs": elsewhere},
                ))
            elif d.level == ir.Level.TEMPORAL:
                f.append(Finding(
                    id=f"unchecked-property:{d.name}",
                    severity="info" if elsewhere else "warning",
                    category="liveness",
                    title=f"{d.name} looks like a property but is never checked",
                    detail=f"{{{{def:{d.name}}}}} is a condition about whole behaviors (over time), but it is not "
                    "listed as a PROPERTY in the configuration and nothing else uses it." + where,
                    subjects=[d.name],
                    evidence={"other_configs": elsewhere},
                ))

    if model is not None and not model.invariants:
        names = [n for n, _ in folded]
        everywhere = [n for n, e in folded if e]
        detail = ("The configuration lists no INVARIANT, so this run only explores the states (and checks the "
                  "listed properties); it does not verify any safety rule of the design.")
        if names:
            detail += (" The spec defines conditions that look like invariants: "
                       + _names(["{{def:%s}}" % n for n in names]) + ".")
        if names and len(everywhere) == len(names):
            files = sorted({c for _n, e in folded for c in e})
            detail += (" All of them are listed in other configurations in the same folder ("
                       + _names(files) + "), so they may be checked by different runs.")
        f.append(Finding(
            id="no-invariants",
            severity="warning" if (names and len(everywhere) == len(names) and model.properties) else "error",
            category="invariants",
            title="No invariants are checked by this configuration",
            detail=detail,
            subjects=names,
        ))

    # ---- actions never wired in ------------------------------------------------------
    next_tree = spec.next_tree
    for m in spec.modules.values():
        if m.name not in visible:
            continue
        for d in m.definitions:
            if d.level != ir.Level.ACTION or not d.vars_primed:
                continue
            if set(d.roles) & {ir.ROLE_ACTION, ir.ROLE_ACTION_GROUP, ir.ROLE_ACTION_FRAGMENT, ir.ROLE_NEXT,
                               ir.ROLE_ACTION_CONSTRAINT}:
                continue
            if d.name in used or d.name in cfg_names:
                continue
            if next_tree is None:
                continue
            f.append(Finding(
                id=f"unwired-action:{d.name}",
                severity="error",
                category="actions",
                title=f"{d.name} changes the state but is never part of the model",
                detail=f"{{{{def:{d.name}}}}} describes a step that changes "
                f"{_names(['{{var:%s}}' % v for v in d.vars_primed])}, but the next-state relation never uses it, "
                "so the model checker never takes this step. Whatever it is meant to model is not verified.",
                subjects=[d.name],
            ))

    # ---- variables ------------------------------------------------------------------
    from .english import variable_summaries

    vs = variable_summaries(spec)
    changed = set(next_tree.vars_primed) if next_tree is not None else set()
    checked_props: dict[str, list[str]] = {}
    if model is not None:
        for n in model.properties:
            d = by_name.get(n)
            if d is not None:
                for v in d.vars_read + d.vars_primed:
                    checked_props.setdefault(v, []).append(n)
    has_invs = model is not None and bool(model.invariants)
    for v in sorted(vs):
        s = vs[v]
        if has_invs and not s.constrained_by and not checked_props.get(v):
            f.append(Finding(
                id=f"unchecked-variable:{v}",
                severity="warning",
                category="invariants",
                title=f"Nothing checks {v}",
                detail=f"No checked invariant or property (other than the type check) looks at {{{{var:{v}}}}}. "
                "If it held a wrong value, no check would notice.",
                subjects=[v],
            ))
        if next_tree is not None and v not in changed:
            f.append(Finding(
                id=f"constant-variable:{v}",
                severity="warning",
                category="model",
                title=f"{v} never changes - is it really state?",
                detail=f"No step of the model ever changes {{{{var:{v}}}}}; it keeps its initial value forever. "
                "Either an action that should update it is missing, or it is really a constant.",
                subjects=[v],
            ))

    # ---- invariants that cannot change -------------------------------------------------
    if model is not None and next_tree is not None:
        for n in model.invariants:
            d = by_name.get(n)
            if d is None:
                continue
            if not d.vars_read:
                f.append(Finding(
                    id=f"stateless-invariant:{n}",
                    severity="warning",
                    category="invariants",
                    title=f"{n} does not look at the state at all",
                    detail=f"{{{{def:{n}}}}} reads no variable, so it is either always true or always false; "
                    "it cannot catch any mistake in the behavior.",
                    subjects=[n],
                ))
            elif not (set(d.vars_read) & changed):
                f.append(Finding(
                    id=f"constant-invariant:{n}",
                    severity="warning",
                    category="invariants",
                    title=f"{n} only looks at values that never change",
                    detail=f"{{{{def:{n}}}}} reads only {_names(['{{var:%s}}' % v for v in d.vars_read])}, which no "
                    "step ever changes. If it holds initially it holds forever, so it checks nothing about the "
                    "behavior.",
                    subjects=[n],
                ))

    # ---- ghost variables ----------------------------------------------------------------
    for m in spec.modules.values():
        if m.name not in visible:
            continue
        for var in m.variables:
            if not var.doc or not re.search(r"\b(ghost|history)\b", var.doc, re.IGNORECASE):
                continue
            if next_tree is not None and var.name not in changed:
                f.append(Finding(
                    id=f"ghost-never-changes:{var.name}",
                    severity="error",
                    category="invariants",
                    title=f"The bookkeeping variable {var.name} never changes",
                    detail=f"{{{{var:{var.name}}}}} is described as a ghost/history variable (it exists only to "
                    "state the checks), but no step updates it. Checks that use it compare against a value that "
                    "never moves, so they are trivially true.",
                    subjects=[var.name],
                ))
            else:
                f.append(Finding(
                    id=f"ghost-variable:{var.name}",
                    severity="info",
                    category="invariants",
                    title=f"{var.name} is bookkeeping for the checks, not part of the real system",
                    detail=f"{{{{var:{var.name}}}}} is described as a ghost/history variable. Checks that use it are "
                    "only meaningful if it is updated exactly when the real event happens - look at where it "
                    f"changes: {_names(['{{action:%s}}' % a for a in vs[var.name].modified_by]) or 'no action'}.",
                    subjects=[var.name],
                ))

    # ---- strong progress assumptions -------------------------------------------------------
    if model is not None and model.properties:
        from .english import fairness_conditions

        conds = fairness_conditions(spec)
        next_names = {d.name for d in defs if ir.ROLE_NEXT in d.roles}
        strong = [a for k, a, _p in conds if k == "strong"]
        whole = [a for _k, a, _p in conds if a.strip() in next_names]
        if strong or whole:
            parts = []
            if strong:
                parts.append(f"strong fairness on {_plural(len(strong), 'action')}")
            if whole:
                parts.append("fairness on the whole next-state relation (" + _names(["`%s`" % a for a in whole]) + ")")
            f.append(Finding(
                id="strong-fairness",
                severity="warning",
                category="liveness",
                title="Progress is checked under strong assumptions",
                detail="The progress properties are checked assuming " + " and ".join(parts) + ". Such assumptions "
                "can make a property hold only because the model promises that things eventually happen; check "
                "that the real system (network, scheduler, retries) really guarantees them.",
                evidence={"strong": strong, "whole_next": whole},
            ))

    # ---- proofs ---------------------------------------------------------------------------
    if proofs is None:
        root = spec.modules.get(spec.root)
        if root is not None and root.path:
            from .proofs import proofs_for

            proofs, proof_specs = proofs_for(root.path, spec)
        else:
            proofs = []
    if proofs:
        from .proofs import proof_findings

        f += proof_findings(spec, proofs, proof_specs)

    # ---- refinement claims ---------------------------------------------------------------
    from .refinement import refinements

    for ref in refinements(spec):
        tag = ref.instance_name or ref.abstract_module
        simple = ref.abstract_module
        for e in ref.mapping:
            if e.kind == "variable" and not e.impl_variables:
                f.append(Finding(
                    id=f"refinement-constant-mapping:{tag}:{e.abstract_name}",
                    severity="error",
                    category="refinement",
                    title=f"In the claimed simple view {simple}, {e.abstract_name} can never change",
                    detail=f"{e.abstract_name} of {simple} is computed as `{' '.join(e.tla.split())}`, which does "
                    "not depend on any variable of the model. That part of the simple spec never changes, so the "
                    "claim says nothing about it.",
                    subjects=[e.abstract_name],
                    evidence={"instance": tag, "tla": e.tla},
                ))
        if not ref.checked_by_cfg and not ref.checked_by_theorem:
            what = (f" ({_names(['{{def:%s}}' % c for c in ref.claim_definitions])})"
                    if ref.claim_definitions else "")
            f.append(Finding(
                id=f"refinement-unchecked:{tag}",
                severity="warning",
                category="refinement",
                title=f"Claims to behave like {simple}, but nothing checks it",
                detail=f"The model maps its state onto {simple}{what}, but no configuration lists the claim as a "
                "PROPERTY and no theorem states it. Until it is checked, the simple spec says nothing about this "
                "model.",
                subjects=list(ref.claim_definitions),
                evidence={"instance": tag},
            ))
        if ref.abstract_has_fairness and not ref.claim_includes_fairness and ref.abstract_spec:
            f.append(Finding(
                id=f"refinement-fairness:{tag}",
                severity="info",
                category="refinement",
                title=f"The claim covers only the safety part of {simple}",
                detail=f"{simple} has fairness conditions (things that must eventually happen), but the claim refers "
                f"to `{(ref.instance_name + '!') if ref.instance_name else ''}{ref.abstract_spec}`, which does not "
                "include them. So the model is not "
                f"claimed to make the same progress as {simple}.",
                evidence={"instance": tag, "abstract_spec": ref.abstract_spec},
            ))

    # ---- author-written step labels ----------------------------------------------------------
    for dname, unknown, template in getattr(ctx, "dropped_labels", []):
        f.append(Finding(
            id=f"label-template:{dname}",
            severity="info",
            category="analysis",
            title=f"label template for {dname} mentions unknown name {unknown}",
            detail=f"The `@tlaviz:` label `{template}` written for {{{{def:{dname}}}}} uses `{{{unknown}}}`, which is "
            "neither a parameter of it nor a variable chosen around it in the next-state relation, so the label "
            "is not used.",
            subjects=[dname],
            evidence={"template": template, "unknown": unknown},
        ))

    # ---- comments that may title a group of definitions ---------------------------------------
    f += _group_comment_findings(spec)

    # ---- uncertain analysis ------------------------------------------------------------
    unc = sorted({d.name for d in defs if d.uncertain})
    if unc:
        f.append(Finding(
            id="analysis-uncertain",
            severity="info",
            category="analysis",
            title="Some definitions could not be fully analyzed on their own",
            detail=f"{_names(['{{def:%s}}' % n for n in unc])} take operators or formulas as parameters, so "
            "which variables they change depends on how they are used. Where they are used, the analysis "
            "follows the actual arguments.",
            subjects=unc,
        ))

    # ---- summary -------------------------------------------------------------------
    if model is not None and spec.ok:
        model = type(model)(**{k: getattr(model, k) for k in model.__dataclass_fields__})
        model.invariants = [n for n in model.invariants if n in by_name]
        model.properties = [n for n in model.properties if n in by_name]
        parts = []
        if model.invariants:
            parts.append(f"{_plural(len(model.invariants), 'invariant')} ("
                         + _names(['{{def:%s}}' % n for n in model.invariants]) + ")")
        if model.properties:
            parts.append(f"{_plural(len(model.properties), 'property')}".replace("propertys", "properties")
                         + " (" + _names(['{{def:%s}}' % n for n in model.properties]) + ")")
        if parts:
            behavior = model.specification or (f"{model.init} / {model.next}" if model.init else "?")
            f.append(Finding(
                id="checked-summary",
                severity="ok",
                category="invariants",
                title="What this configuration checks",
                detail=f"Starting from the behavior {{{{def:{behavior}}}}}" if model.specification else
                f"Starting from {{{{def:{model.init}}}}} and taking {{{{def:{model.next}}}}} steps"
                if model.init and model.next else "Checks",
                subjects=list(model.invariants) + list(model.properties),
            ))
            f[-1].detail += ", the model checker verifies " + " and ".join(parts) + "."
    return _sorted(f)


def _sorted(f: list[Finding]) -> list[Finding]:
    return sorted(f, key=lambda x: (_SEVERITY_ORDER.get(x.severity, 9), x.category, x.id))


def _group_comment_findings(spec: SpecIR) -> list[Finding]:
    """A doc comment ending with ":", or followed by 2+ more definitions with no blank line or
    comment between them, may describe all of them but is attached to the first one only.
    Not reported in densely written modules where the comment itself directly follows code
    (there, adjacency says nothing about grouping)."""
    from .english import _visible_modules

    out = []
    visible = _visible_modules(spec)
    for m in spec.modules.values():
        if m.name not in visible:
            continue
        try:
            with open(m.path or "", encoding="utf-8") as fh:
                lines = fh.read().split("\n")
        except OSError:
            continue

        def after_gap(line: int) -> bool:
            """The comment block above ``line`` starts after a blank line (or the module header)."""
            j = line - 2  # 0-based index of the line above
            while j >= 0 and lines[j].strip().startswith(("\\*", "(*", "*")):
                j -= 1
            return j < 0 or not lines[j].strip() or lines[j].strip().startswith("----")

        ds = sorted(m.definitions, key=lambda d: (d.loc.line, d.loc.col))
        for i, d in enumerate(ds):
            if not d.doc:
                continue
            follow = []
            prev = d
            for nxt in ds[i + 1:]:
                if nxt.doc is not None or nxt.loc.line != prev.loc.end_line + 1:
                    break
                follow.append(nxt.name)
                prev = nxt
            colon = d.doc.rstrip().endswith(":")
            if len(follow) < 2 and not colon or not after_gap(d.loc.line):
                continue
            text = " ".join(d.doc.split())
            m = re.match(r"(.+?[.!?:])(\s|$)", text)
            first = m.group(1) if m else text
            if len(first) > 120:
                first = first[:119].rstrip() + "…"
            if follow:
                why = ("but " + ", ".join("{{def:%s}}" % n for n in follow)
                       + (" follows" if len(follow) == 1 else " follow") + " it directly")
            else:
                why = "but it ends with a colon"
            out.append(Finding(
                id=f"group-comment:{d.name}",
                severity="info",
                category="analysis",
                title=f"comment above {d.name} may describe several definitions",
                detail=f"The comment \u201c{first}\u201d is shown as the description of {{{{def:{d.name}}}}} only, "
                f"{why}. If it describes a group, put a blank line after it: tlaviz then shows it as a section "
                "heading instead of as the description of one definition.",
                subjects=[d.name] + follow,
                evidence={"comment": d.doc, "following": follow},
            ))
    return out
