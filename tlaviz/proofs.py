"""Static analysis of TLAPS proofs (no tlapm run).

Public API::

    find_proof_modules(spec_path) -> list[str]
    analyze_proofs(spec) -> list[ProofReport]
    proof_findings(spec, reports) -> list[Finding]

Everything comes from SANY's semantic tree: ``TheoremNode`` (statement +
proof), proof steps (``steps`` of ``TheoremNodeRef``), step labels
(``TheoremDefNode`` names such as ``<1>1``; unnamed steps take their label from
the source text), ``by`` (facts / ``DEF`` definitions), ``obvious`` and
``omitted``.  Statements are translated with :mod:`tlaviz.english`.

Proof-outline convention: a theorem's ``proof`` is either a leaf
(``kind`` ``"by"`` / ``"obvious"`` / ``"omitted"``, carrying ``uses``/``defs``)
or a ``kind="step"`` node with empty label whose children are the top-level
steps.  Every step's own proof is a child of that step: a leaf node, or its
sub-steps.  ``uses``/``defs`` are only set on ``"by"`` leaves (and on ``USE``
steps).
"""

from __future__ import annotations

import os
import re
import xml.etree.ElementTree as ET

from . import ir
from .analyze import analysis_context, analyze
from .english import ATOM, PHRASE, REL, Translator, _code, _join_list, _lower
from .ir import Loc, SpecIR
from .review_types import Finding, ProofReport, ProofStep, Prose, TheoremSummary
from .sany import first_child, loc_of, operands, operator_ref, ref_uid

_THEOREM_KINDS = ("THEOREM", "LEMMA", "PROPOSITION", "COROLLARY")


# --------------------------------------------------------------------------
# Finding proof modules
# --------------------------------------------------------------------------


def _strip_comments(text: str) -> str:
    text = re.sub(r"\\\*[^\n]*", "", text)
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def _extends(code: str) -> set[str]:
    """Modules named by EXTENDS in (comment-free) source text."""
    out: set[str] = set()
    for m in re.finditer(r"\bEXTENDS\s+([A-Za-z0-9_]+(?:\s*,\s*[A-Za-z0-9_]+)*)", code):
        out |= {x.strip() for x in m.group(1).split(",")}
    return out


def _imports(code: str) -> set[str]:
    """Modules named by EXTENDS / INSTANCE in (comment-free) source text."""
    return _extends(code) | set(re.findall(r"\bINSTANCE\s+([A-Za-z0-9_]+)", code))


def find_proof_modules(spec_path: str) -> list[str]:
    """``.tla`` files in the spec's folder that EXTEND/INSTANCE the spec (or a module
    it EXTENDS) and state at least one THEOREM/LEMMA/PROPOSITION/COROLLARY.  Modules the
    spec merely INSTANCEs do not count: a proof about them is about another system.

    Lexical scan (fast, no SANY); the spec itself is included when it contains
    theorems.  Returns sorted absolute paths.
    """
    spec_path = os.path.abspath(spec_path)
    folder = os.path.dirname(spec_path)
    root = os.path.splitext(os.path.basename(spec_path))[0]
    codes: dict[str, str] = {}
    for name in sorted(os.listdir(folder)):
        if name.endswith(".tla"):
            try:
                with open(os.path.join(folder, name), encoding="utf-8", errors="replace") as fh:
                    codes[name[:-4]] = _strip_comments(fh.read())
            except OSError:
                continue
    # Modules the reviewed spec IS (itself + what it EXTENDS, transitively, within the folder).  Modules it
    # only INSTANCEs are other systems (e.g. the simpler spec it refines), so their proofs are not about it.
    family = {root}
    todo = [root]
    while todo:
        m = todo.pop()
        for e in _extends(codes.get(m, "")):
            if e in codes and e not in family:
                family.add(e)
                todo.append(e)
    thm_re = re.compile(r"^\s*(?:" + "|".join(_THEOREM_KINDS) + r")\b", re.MULTILINE)
    if thm_re.search(codes.get(root, "")):
        return [spec_path]  # reviewing a proof module itself
    out = []
    for name, code in codes.items():
        if not thm_re.search(code):
            continue
        if name == root or _imports(code) & family:
            out.append(os.path.join(folder, name + ".tla"))
    return sorted(out)


# --------------------------------------------------------------------------
# Proof outline
# --------------------------------------------------------------------------


class _ProofReader:
    def __init__(self, spec: SpecIR):
        self.spec = spec
        self.ctx = analysis_context(spec)
        self.an = self.ctx.analyzer if self.ctx else None
        self.tr = Translator(self.ctx) if self.ctx else None

    # -- small helpers -------------------------------------------------------------
    def name_of(self, ref: ET.Element) -> str:
        n = self.an.tree.name(ref_uid(ref))
        return n or self.an.elem_text(ref)

    def label_of(self, node: ET.Element) -> str:
        d = node.find("definition/TheoremDefRef")
        if d is not None:
            return self.an.tree.name(ref_uid(d)) or ""
        loc = loc_of(node)
        if loc is not None:
            m = re.match(r"\s*(<\d+>[A-Za-z0-9_]*\.?|<\*>|<\+>)", self.an.text(loc))
            if m:
                return m.group(1).rstrip(".")
        return ""

    def leaf(self, node: ET.Element) -> ProofStep | None:
        """The leaf proof (by / obvious / omitted) attached to a theorem/step node."""
        for ch in node:
            if ch.tag == "omitted":
                return ProofStep(label="", kind="omitted", tla=self.an.text(loc_of(ch)) if loc_of(ch) else "OMITTED",
                                 loc=loc_of(ch))
            if ch.tag == "obvious":
                return ProofStep(label="", kind="obvious", tla="OBVIOUS", loc=loc_of(ch))
            if ch.tag == "by":
                uses, defs = self.facts_defs(ch)
                return ProofStep(label="", kind="by", tla=self.an.text(loc_of(ch)) if loc_of(ch) else "",
                                 loc=loc_of(ch), uses=uses, defs=defs)
        return None

    def facts_defs(self, by: ET.Element) -> tuple[list[str], list[str]]:
        uses: list[str] = []
        defs: list[str] = []
        facts = by.find("facts")
        for f in (facts if facts is not None else []):
            if f.tag == "OpApplNode" and not operands(f):
                ref = operator_ref(f)
                uses.append(self.name_of(ref) if ref is not None else self.an.elem_text(f))
            elif f.tag.endswith("Ref") and f.find("UID") is not None:
                uses.append(self.name_of(f))
            elif f.tag == "ModuleInstanceKind":
                uses.append((f.findtext("uniquename") or "").strip())
            else:
                uses.append(" ".join(self.an.elem_text(f).split()))
        ds = by.find("defs")
        for d in (ds if ds is not None else []):
            if d.find("UID") is not None:
                defs.append(self.name_of(d))
        return uses, defs

    def body_of(self, node: ET.Element) -> ET.Element | None:
        return first_child(node.find("body"))

    def assume_prove(self, ap: ET.Element, suffices: bool = False) -> Prose:
        assumes = ap.find("assumes")
        prove = first_child(ap.find("prove"))
        parts = []
        for a in (assumes if assumes is not None else []):
            if a.tag == "NewSymbNode":
                parts.append(_code(self.an.elem_text(a)))
            else:
                parts.append(self.tr.ph(a, True).text)
        goal = self.tr.ph(prove, True).text if prove is not None else "`?`"
        if suffices:
            text = (f"It is enough to show that, assuming {_join_list(parts)}, {goal}" if parts
                    else f"It is enough to show that {goal}")
        else:
            text = f"Assuming {_join_list(parts)}, {goal}" if parts else _cap(goal)
        return Prose(text, [], self.an.elem_text(ap), loc_of(ap))

    def step(self, node: ET.Element) -> ProofStep:
        an = self.an
        label = self.label_of(node)
        body = self.body_of(node)
        loc = loc_of(node)
        kind = "step"
        statement: Prose | None = None
        if node.find("suffices") is not None:
            kind = "suffices"
        if body is not None:
            bname = an.appl_builtin(body)
            if bname == "$Qed":
                kind = "qed"
                statement = Prose("This completes the proof of the goal.", [], "QED", loc_of(body))
            elif bname == "$Pfcase" and operands(body):
                kind = "case"
                p = self.tr.ph(operands(body)[0], True)
                statement = Prose(f"Case: {p.text}", [], an.elem_text(body), loc_of(body), p.fallback)
            elif bname in ("$Pick", "$Have", "$Take", "$Witness"):
                kind = bname[1:].lower()
                statement = Prose(_code(an.elem_text(body)), [], an.elem_text(body), loc_of(body), True)
            elif body.tag == "AssumeProveNode":
                statement = self.assume_prove(body, suffices=kind == "suffices")
            else:
                _shape, _s, _p, p = self.classify(body)
                if kind == "suffices":
                    statement = Prose("It is enough to show that " + _lower(p.text), p.children, p.tla, p.loc,
                                      p.fallback)
                else:
                    statement = p
        children: list[ProofStep] = []
        lf = self.leaf(node)
        if lf is not None:
            children.append(lf)
        steps = node.find("steps")
        if steps is not None:
            children += self.steps(steps)
        return ProofStep(label=label, kind=kind, statement=statement, tla=an.text(loc) if loc else "", loc=loc,
                         children=children)

    def steps(self, steps: ET.Element) -> list[ProofStep]:
        out = []
        for ch in steps:
            if ch.tag == "TheoremNodeRef":
                n = self.an.tree.node(ref_uid(ch))
                if n is not None:
                    out.append(self.step(n))
            elif ch.tag == "TheoremNode":
                out.append(self.step(ch))
            elif ch.tag == "UseOrHideNode":
                uses, defs = self.facts_defs(ch)
                hide = ch.find("hide") is not None
                out.append(ProofStep(label="", kind="by", tla=self.an.elem_text(ch), loc=loc_of(ch), uses=uses,
                                     defs=defs, statement=Prose(("Hide " if hide else "Use ") + _join_list(
                                         [_code(u) for u in uses + defs]) + "."), ))
            elif ch.tag == "DefStepNode":
                names = [self.name_of(r) for r in ch if r.find("UID") is not None]
                out.append(ProofStep(label=self.label_of(ch), kind="step", tla=self.an.elem_text(ch), loc=loc_of(ch),
                                     statement=Prose("Defines " + _join_list([_code(n) for n in names]) + ".")))
            elif ch.tag in ("location", "level"):
                continue
            else:
                out.append(ProofStep(label="", kind="step", tla=self.an.elem_text(ch), loc=loc_of(ch),
                                     statement=Prose(_code(self.an.elem_text(ch)), fallback=True)))
        return out

    def proof_of(self, node: ET.Element) -> ProofStep | None:
        lf = self.leaf(node)
        if lf is not None:
            return lf
        steps = node.find("steps")
        if steps is not None:
            return ProofStep(label="", kind="step", loc=loc_of(steps), tla=self.an.text(loc_of(steps)) if loc_of(steps)
                             else "", children=self.steps(steps))
        return None

    # -- statements ------------------------------------------------------------------
    def op_name(self, e: ET.Element | None) -> str | None:
        """Name of a zero-argument user definition referenced by ``e``."""
        if e is None or e.tag != "OpApplNode" or operands(e):
            return None
        ref = operator_ref(e)
        if ref is None or ref.tag != "UserDefinedOpKindRef" or self.an.is_std(ref_uid(ref)):
            return None
        return self.an.tree.name(ref_uid(ref))

    def classify(self, body: ET.Element) -> tuple[str | None, str | None, str | None, Prose]:
        """(shape, spec_name, invariant_name, English) of a theorem statement."""
        an, tr = self.an, self.tr
        tla = an.elem_text(body)
        loc = loc_of(body)
        if body.tag == "AssumeProveNode":
            return None, None, None, self.assume_prove(body)
        if an.appl_builtin(body) == "=>" and len(operands(body)) == 2:
            lhs, rhs = operands(body)
            # Spec => []P
            if an.appl_builtin(rhs) == "[]" and len(operands(rhs)) == 1:
                s_name = self.op_name(lhs)
                inner = operands(rhs)[0]
                p_name = self.op_name(inner)
                if s_name is not None:
                    what = "{{def:%s}}" % p_name if p_name else tr.wrap(tr.ph(inner, True), (ATOM, PHRASE, REL))
                    return ("spec_implies_always", s_name, p_name,
                            Prose(f"Every behavior allowed by {{{{def:{s_name}}}}} always satisfies {what}", [], tla,
                                  loc))
            # P /\ [Next]_v => P'
            if an.appl_builtin(lhs) in ("\\land", "$ConjList") and an.appl_builtin(rhs) == "'":
                ops = operands(lhs)
                p_rhs = self.op_name(operands(rhs)[0]) if len(operands(rhs)) == 1 else None
                p_lhs = [self.op_name(x) for x in ops]
                acts = [x for x in ops if an.appl_builtin(x) == "$SquareAct" or (an.tree.level(
                    ref_uid(operator_ref(x))) if x.tag == "OpApplNode" and operator_ref(x) is not None else 0) == 2]
                if p_rhs is not None and p_rhs in p_lhs and acts:
                    act = acts[0]
                    if an.appl_builtin(act) == "$SquareAct":
                        n = self.op_name(operands(act)[0])
                        step = ("any single step of {{def:%s}} (or a step that changes nothing)" % n) if n else \
                            "any single step (or no change)"
                    else:
                        n = self.op_name(act)
                        step = ("any single step of {{def:%s}}" % n) if n else "any single step"
                    return ("inductive_step", None, p_rhs,
                            Prose(f"{_cap(step)} from a state satisfying {{{{def:{p_rhs}}}}} leads to a state "
                                  f"satisfying {{{{def:{p_rhs}}}}}", [], tla, loc))
            # Init => P
            i_name = self.op_name(lhs)
            p_name = self.op_name(rhs)
            if i_name is not None and p_name is not None:
                uid = self.ctx.uid_of(i_name)
                d = self.ctx.defs.get(uid) if uid is not None else None
                if d is not None and (ir.ROLE_INIT in d.roles or d.name == "Init") and d.level <= ir.Level.STATE \
                        and (an.tree.level(self.ctx.uid_of(p_name)) or 0) <= 1:
                    return ("init_implies", None, p_name,
                            Prose(f"The starting states (described by {{{{def:{i_name}}}}}) satisfy "
                                  f"{{{{def:{p_name}}}}}", [], tla, loc))
            p = tr.prose(body, True)
            return "implication", None, None, Prose(p.text, p.children, tla, loc, p.fallback)
        p = tr.prose(body, True)
        return None, None, None, Prose(p.text, p.children, tla, loc, p.fallback)

    def theorem(self, module: str, uid: int, kind: str, name: str | None, loc: Loc,
                doc: str | None = None) -> TheoremSummary:
        node = self.an.tree.node(uid)
        body = self.body_of(node)
        shape = s_name = p_name = None
        statement = None
        if body is not None:
            shape, s_name, p_name, statement = self.classify(body)
        proof = self.proof_of(node)
        ts = TheoremSummary(
            name=name, kind=kind, module=module, loc=loc, statement=statement,
            tla=self.an.text(loc), shape=shape, spec_name=s_name, invariant_name=p_name, proof=proof,
            has_proof=proof is not None, omitted=_has_omitted(proof), doc=doc,
        )
        return ts


def _cap(text: str) -> str:
    return text[0].upper() + text[1:] if text and text[0].islower() else text


def _has_omitted(p: ProofStep | None) -> bool:
    if p is None:
        return False
    return p.kind == "omitted" or any(_has_omitted(c) for c in p.children)


def _walk(p: ProofStep | None):
    if p is None:
        return
    yield p
    for c in p.children:
        yield from _walk(c)


def analyze_proofs(spec: SpecIR) -> list[ProofReport]:
    """One :class:`ProofReport` per user module of ``spec`` that states theorems.

    ``assumptions`` lists every ASSUME/AXIOM of the user modules in scope (in
    English); ``axioms`` the AXIOM declarations (name, or verbatim text when
    unnamed).  ``inductive_invariants``: P of ``P /\\ [N]_v => P'`` lemmas and P of
    ``Spec => []P`` proof steps used to derive a theorem about another invariant.
    """
    r = _ProofReader(spec)
    if r.ctx is None:
        return []
    an = r.an
    # assumptions of all user modules (the proofs may cite any of them)
    assumptions: list[Prose] = []
    axioms: list[str] = []
    for m in spec.modules.values():
        for a in m.assumptions:
            word = _first_word(a.source)
            uid = _assume_uid(an, a.loc)
            body = None
            if uid is not None:
                node = an.tree.node(uid)
                body = first_child(node.find("body")) if node is not None else None
                if body is not None and body.tag == "AssumeDef":
                    body = _assume_def_expr(body)
            if body is not None:
                p = r.tr.prose(body, True)
            else:
                p = Prose(_code(a.source), fallback=True)
            label = ("Axiom" if word == "AXIOM" else "Assumption") + (f" {_code(a.name)}" if a.name else "")
            kids = list(p.children)
            if a.doc:
                kids.append(Prose(f"Author's comment (unverified): {a.doc}", [], role="doc"))
            assumptions.append(Prose(f"{label}: {_lower(p.text)}" if not p.children else f"{label}:",
                                     kids, a.source, a.loc, p.fallback))
            if word == "AXIOM":
                axioms.append(a.name or a.source)
    reports = []
    for m in spec.modules.values():
        if not m.theorems:
            continue
        rep = ProofReport(module=m.name, path=m.path, assumptions=list(assumptions), axioms=list(axioms))
        for t in m.theorems:
            uid = _theorem_uid(an, t.loc)
            if uid is None:
                continue
            rep.theorems.append(r.theorem(m.name, uid, t.kind, t.name, t.loc, t.doc))
        inv: list[str] = []
        for t in rep.theorems:
            if t.shape == "inductive_step" and t.invariant_name and t.invariant_name not in inv:
                inv.append(t.invariant_name)
        for t in rep.theorems:
            if t.shape != "spec_implies_always":
                continue
            for st in _walk(t.proof):
                if st.statement is None or not st.tla:
                    continue
                m2 = re.search(r"=>\s*\[\]\s*([A-Za-z_][A-Za-z0-9_]*)\s*$", " ".join(st.statement.tla.split()))
                if m2 and m2.group(1) != t.invariant_name and m2.group(1) not in inv:
                    inv.append(m2.group(1))
        rep.inductive_invariants = inv
        reports.append(rep)
    return reports


def _first_word(text: str) -> str:
    m = re.match(r"\s*([A-Z]+)", text)
    return m.group(1) if m else ""


def _theorem_uid(an, loc: Loc) -> int | None:
    for uid, node in an.tree.entries.items():
        if node.tag == "TheoremNode" and loc_of(node) == loc:
            return uid
    return None


def _assume_uid(an, loc: Loc) -> int | None:
    for uid, node in an.tree.entries.items():
        if node.tag == "AssumeNode" and loc_of(node) == loc:
            return uid
    return None


def _assume_def_expr(e: ET.Element) -> ET.Element | None:
    for ch in e:
        if ch.tag not in ("location", "level", "uniquename"):
            return ch
    return None


# --------------------------------------------------------------------------
# Findings
# --------------------------------------------------------------------------


def _is_false(an, e: ET.Element | None) -> bool:
    return e is not None and an.appl_builtin(e) == "FALSE" and not operands(e)


def proof_findings(spec: SpecIR, reports: list[ProofReport], proof_specs: dict[str, SpecIR] | None = None) -> list[Finding]:
    """Checklist findings about proofs of the model ``spec``.

    ``reports`` come from :func:`analyze_proofs` on the proof modules;
    ``proof_specs`` maps a report's module name to the SpecIR it was analyzed
    from (needed to compare the proved spec's next-state relation with the
    model-checked one; when missing, those checks are skipped).
    """
    f: list[Finding] = []
    model = spec.model
    checked_invs = list(model.invariants) if model is not None else []
    checked_spec = model.specification if model is not None else None
    if checked_spec is None:
        specs = [d.name for m in spec.modules.values() for d in m.definitions if ir.ROLE_SPEC in d.roles]
        checked_spec = specs[0] if specs else None
    model_next = _spec_next(spec, checked_spec) if checked_spec else None
    proof_specs = proof_specs or {}
    seen_assume: set[str] = set()
    for rep in reports:
        pspec = proof_specs.get(rep.module)
        mod = rep.module
        # unproved / skipped
        for t in rep.theorems:
            tname = t.name or f"{t.kind.lower()} at line {t.loc.line if t.loc else '?'}"
            if not t.has_proof:
                f.append(Finding(
                    id=f"proof-missing:{mod}:{tname}",
                    severity="error",
                    category="proofs",
                    title=f"{tname} is stated but not proved",
                    detail=f"The {t.kind.lower()} {_code(tname)} in {mod} has no proof at all. The proof checker "
                    "accepts it as an assumption, so anything that relies on it is unproven.",
                    subjects=[tname],
                ))
            skipped = [s for s in _walk(t.proof) if s.kind == "omitted"]
            if skipped:
                where = [_parent_label(t.proof, sk) for sk in skipped]
                if any(w is None for w in where):
                    what = "The whole proof of %s is marked OMITTED: it is accepted without being checked." % _code(tname)
                    title = f"The proof of {tname} was skipped"
                else:
                    what = (f"In the proof of {_code(tname)}, step{'s' if len(where) > 1 else ''} "
                            f"{_join_list([_code(w) for w in where])} {'are' if len(where) > 1 else 'is'} marked "
                            "OMITTED: accepted without being checked.")
                    title = f"This step of the proof of {tname} was skipped" if len(where) == 1 else \
                        f"Steps of the proof of {tname} were skipped"
                f.append(Finding(
                    id=f"proof-omitted:{mod}:{tname}",
                    severity="error",
                    category="proofs",
                    title=title,
                    detail=what,
                    subjects=[tname],
                    evidence={"steps": where},
                ))
        # assumptions taken as given
        given: list[str] = []
        for a in rep.assumptions:
            key = a.tla
            if key in seen_assume:
                continue
            seen_assume.add(key)
            given.append(a.text)
            mfalse = re.match(r"\s*(ASSUME|ASSUMPTION|AXIOM)\b(?:\s+([A-Za-z0-9_]+)\s*==)?\s*FALSE\s*$", a.tla)
            if mfalse:
                aid = mfalse.group(2) or (f"line {a.loc.line}" if a.loc else "?")
                f.append(Finding(
                    id=f"assume-false:{aid}",
                    severity="error",
                    category="proofs",
                    title="An assumption is simply FALSE - with it anything can be proved",
                    detail=f"{_code(a.tla)} assumes something impossible. Every proof that may use it proves "
                    "nothing.",
                    evidence={"tla": a.tla},
                ))
        used_axioms = sorted({u for t in rep.theorems for s in _walk(t.proof) for u in s.uses
                              if u in rep.axioms})
        if rep.axioms:
            f.append(Finding(
                id=f"proof-axioms:{mod}",
                severity="warning",
                category="proofs",
                title="The proof takes these as given without proof",
                detail="AXIOM declarations are accepted without proof: "
                + _join_list([_code(x) for x in rep.axioms])
                + (f" (cited by the proof: {_join_list([_code(x) for x in used_axioms])})" if used_axioms else "")
                + ". If one of them is wrong, the proof is worthless.",
                subjects=list(rep.axioms),
            ))
        cited_assumes = sorted({u for t in rep.theorems for s in _walk(t.proof) for u in s.uses
                                if _is_assumption_name(spec if pspec is None else pspec, u)} - set(rep.axioms))
        if cited_assumes:
            texts = []
            for name in cited_assumes:
                pr = next((a for a in rep.assumptions if re.match(r"\s*\w+\s+%s\s*==" % re.escape(name), a.tla)),
                          None)
                texts.append(pr.text if pr is not None else _code(name))
            f.append(Finding(
                id=f"proof-assumptions:{mod}",
                severity="info",  # a named ASSUME over constants is a normal modelling assumption
                category="proofs",
                title="The proof relies on these assumptions about the constants",
                detail="The proof cites these assumptions (ASSUME), which are not proved: " + " ".join(
                    t if t.endswith(".") else t + "." for t in texts)
                + " TLC checks an ASSUME only for the constant values of the model it runs.",
                subjects=cited_assumes,
            ))
        # theorem shape vs. what is model-checked
        for t in rep.theorems:
            if t.shape != "spec_implies_always":
                continue
            tname = t.name or "theorem"
            if checked_spec and t.spec_name and t.spec_name != checked_spec and pspec is not None:
                their_next = _spec_next(pspec, t.spec_name)
                ours = model_next or "?"
                if their_next is not None and model_next is not None and their_next != model_next:
                    f.append(Finding(
                        id=f"proof-other-spec:{mod}:{tname}",
                        severity="warning",
                        category="proofs",
                        title=f"{tname} is about a different system description than the one model-checked",
                        detail=f"{_code(tname)} proves a property of {{{{def:{t.spec_name}}}}} (steps: "
                        f"{_code(their_next)}), but the model checks {{{{def:{checked_spec}}}}} (steps: "
                        f"{_code(ours)}). A proof about one does not carry over to the other.",
                        subjects=[tname, t.spec_name, checked_spec],
                    ))
            if checked_invs and t.invariant_name and t.invariant_name not in checked_invs:
                f.append(Finding(
                    id=f"proof-other-invariant:{mod}:{tname}",
                    severity="warning",
                    category="proofs",
                    title=f"{tname} proves {t.invariant_name}, which the model does not check",
                    detail=f"{_code(tname)} proves {{{{def:{t.invariant_name}}}}}, but the model checks "
                    f"{_join_list(['{{def:%s}}' % n for n in checked_invs])}. Check that the proved property "
                    "really is (or implies) the rule you care about.",
                    subjects=[tname, t.invariant_name],
                ))
        # case split coverage of inductive steps
        if pspec is not None:
            for t in rep.theorems:
                if t.shape != "inductive_step":
                    continue
                f += _case_coverage(pspec, mod, t)
    return f


def _is_assumption_name(spec: SpecIR, name: str) -> bool:
    return any(a.name == name for m in spec.modules.values() for a in m.assumptions)


def _parent_label(root: ProofStep | None, target: ProofStep) -> str | None:
    for s in _walk(root):
        if target in s.children and s.label:
            return s.label
    return None


def _spec_next(spec: SpecIR, spec_name: str | None) -> str | None:
    """Verbatim N of the ``[][N]_v`` inside definition ``spec_name`` (through referenced specs)."""
    ctx = analysis_context(spec)
    if ctx is None or spec_name is None:
        return None
    an = ctx.analyzer
    uid = ctx.uid_of(spec_name)
    seen: set[int] = set()
    todo = [uid]
    while todo:
        u = todo.pop(0)
        if u is None or u in seen:
            continue
        seen.add(u)
        body = an.tree.body(u)
        if body is None:
            continue
        for n in body.iter("OpApplNode"):
            if an.appl_builtin(n) == "$SquareAct" and operands(n):
                return " ".join(an.elem_text(operands(n)[0]).split())
        for r in body.iter("UserDefinedOpKindRef"):
            ru = ref_uid(r)
            if ru is not None and not an.is_std(ru) and (an.tree.level(ru) or 0) == 3:
                todo.append(ru)
    return None


def _case_coverage(pspec: SpecIR, mod: str, t: TheoremSummary) -> list[Finding]:
    """Info when the CASE split of an inductive step does not name every action of Next."""
    cases = [s for s in _walk(t.proof) if s.kind == "case"]
    if not cases or pspec.next_tree is None:
        return []
    case_text = " ".join(" ".join((s.statement.tla if s.statement else s.tla).split()) for s in cases)
    named = set(re.findall(r"[A-Za-z_][A-Za-z0-9_!]*", case_text))
    actions = []
    for n in pspec.next_tree.children if pspec.next_tree.kind == "or" else [pspec.next_tree]:
        names = _first_calls(n)
        if names:
            actions.append(names)
    missing = sorted({names[0] for names in actions if not (set(names) & named)})
    if not missing:
        return []
    tname = t.name or "lemma"
    stutter = bool(re.search(r"\bUNCHANGED\b", case_text))
    return [Finding(
        id=f"proof-case-gap:{mod}:{tname}",
        severity="info",
        category="proofs",
        title=f"The case split in {tname} does not list every action",
        detail=f"The proof of {_code(tname)} splits into cases, but none of them names "
        f"{_join_list(['{{action:%s}}' % a for a in missing])}"
        + ("" if stutter else " (and there is no case for steps that change nothing)")
        + ". Check that the QED step really covers it - the proof checker will reject the proof if it does not.",
        subjects=[tname] + missing,
        evidence={"missing_actions": missing},
    )]


def _first_calls(n: ir.ActionNode) -> list[str]:
    """Names of calls on the path from a Next disjunct down to its first action (outermost first)."""
    out = []
    while n is not None:
        if n.kind == "call" and n.name:
            out.append(n.name)
        if n.kind == "leaf" or not n.children:
            break
        nxt = None
        for c in n.children:
            if c.kind != "leaf":
                nxt = c
                break
        n = nxt  # type: ignore[assignment]
    return out


def proofs_for(spec_path: str, spec: SpecIR | None = None) -> tuple[list[ProofReport], dict[str, SpecIR]]:
    """Analyze every proof module of ``spec_path`` (see :func:`find_proof_modules`)."""
    reports: list[ProofReport] = []
    specs: dict[str, SpecIR] = {}
    for p in find_proof_modules(spec_path):
        s = spec if (spec is not None and os.path.abspath(p) == os.path.abspath(spec_path)) else analyze(p, None)
        for rep in analyze_proofs(s):
            if rep.module in specs:
                continue
            reports.append(rep)
            specs[rep.module] = s
    return reports, specs
