"""Refinement claims: "this complex model behaves like that simpler spec".

Public API (see docs/architecture.md, "Refinement")::

    refinements(spec, *, spec_dir=None) -> list[Refinement]
    induced_cfg(abstract_path, impl_spec) -> str | None
    induced_model(abstract_path, impl_spec) -> InducedModel | None
    write_induced_model(abstract_path, impl_spec, out_dir) -> tuple[str, str] | None

A refinement is an ``INSTANCE`` of a user module that declares VARIABLES (the
abstract spec).  Everything is read from SANY's tree: substitutions (explicit
``WITH v <- e`` and the implicit same-name ones SANY adds), references to
``Inst!X`` in implementation definitions, and theorems / cfg PROPERTY entries
naming the claim.
"""

from __future__ import annotations

import glob
import os
import re
import shutil
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field

from . import ir
from .analyze import NORMAL, ROOT_ENV, AnalysisContext, analysis_context
from .cfg import read_cfg
from .english import Translator, _code, _visible_modules, explain_definition
from .ir import SpecIR
from .review_types import MappingEntry, Prose, Refinement
from .sany import CONSTANT_KIND, VARIABLE_KIND, first_child, loc_of, operands, operator_ref, ref_uid


def _contains_fairness(an, uid: int, seen: set | None = None) -> bool:
    from .review_static import _contains_builtin

    return _contains_builtin(an, uid, {"$WF", "$SF"}, seen)


def _module_uid_by_name(an, module: str, name: str) -> int | None:
    for tag, uid, _el in an.tree.module_members(module):
        if tag == "UserDefinedOpKindRef" and uid is not None and an.tree.name(uid) == name:
            loc = an.tree.loc(uid)
            if loc is not None and an.instanced_from(uid) is None:
                return uid
    return None


def _cfg_fits(cfg, defined: set[str], constants: set[str]) -> bool:
    named = [cfg.init, cfg.next, cfg.specification] + cfg.invariants + cfg.properties + cfg.constraints
    if any(n and n not in defined and "!" not in n for n in named):
        return False
    # `<-` may replace a definition as well as a constant.
    return all(c in constants for c in cfg.constants) and all(c in constants or c in defined for c in cfg.overrides)


def refinements(spec: SpecIR, *, spec_dir: str | None = None) -> list[Refinement]:
    """Every INSTANCE of a user module with variables, in the root module or modules it EXTENDS.

    * ``mapping``: one entry per abstract variable, then per abstract constant
      (declaration order), with the verbatim substituted expression (or the same
      name when implicit) and its English; a substitution by a definition is
      explained by the definition's body.
    * ``abstract_spec``: the temporal abstract definition referenced as ``Inst!X``.
    * ``claim_definitions``: implementation definitions whose body is ``Inst!X``
      (or a conjunction containing it).
    * ``checked_by_cfg``: ``.cfg`` files in ``spec_dir`` (default: the root
      module's folder) that fit this spec and list a claim definition as PROPERTY.
    * ``checked_by_theorem``: theorems (here or in proof modules found by
      :func:`tlaviz.proofs.find_proof_modules`) of the form ``S => Inst!X`` or
      ``S => Claim``.
    """
    ctx = analysis_context(spec)
    if ctx is None:
        return []
    an = ctx.analyzer
    tr = Translator(ctx)
    visible = _visible_modules(spec)
    root = spec.modules.get(spec.root)
    folder = spec_dir or (os.path.dirname(root.path) if root is not None and root.path else None)
    out: list[Refinement] = []
    for mname in [m for m in spec.modules if m in visible]:
        mod = spec.modules[mname]
        for inst in mod.instances:
            amod = spec.modules.get(inst.module)
            if amod is None or not amod.variables:
                continue
            elem = _instance_elem(an, mname, inst.loc)
            if elem is None:
                continue
            ref = Refinement(impl_module=mname, abstract_module=inst.module, abstract_path=amod.path,
                             instance_name=inst.name, abstract_spec=None)
            ref.mapping = _mapping(spec, ctx, tr, amod, elem, inst.loc, ref.notes)
            restated = _claims(spec, ctx, inst, amod, ref)
            if restated:
                # the claim spells out Init /\ [][... Next]_v itself: its own fairness is what is claimed
                ref.claim_includes_fairness = any(_contains_fairness(an, u) for u in restated)
            elif ref.abstract_spec is not None:
                auid = _module_uid_by_name(an, amod.name, ref.abstract_spec)
                ref.claim_includes_fairness = auid is not None and _contains_fairness(an, auid)
            ref.abstract_has_fairness = any(
                _contains_fairness(an, u) for d in amod.definitions if d.level == ir.Level.TEMPORAL
                for u in [_module_uid_by_name(an, amod.name, d.name)] if u is not None)
            if folder is not None:
                ref.checked_by_cfg = _checked_by_cfg(spec, folder, ref, visible)
                ref.checked_by_theorem = _checked_by_theorem(spec, ref)
            if ref.abstract_spec is None:
                ref.notes.append(f"No definition of this model refers to a behavior of {inst.module} "
                                 f"(such as {inst.name or inst.module}!Spec), so nothing is claimed with it.")
            out.append(ref)
    return out


def _instance_elem(an, module: str, loc) -> ET.Element | None:
    for tag, _uid, el in an.tree.module_members(module):
        if tag == "InstanceNode" and loc_of(el) == loc:
            return el
    return None


def _mapping(spec: SpecIR, ctx: AnalysisContext, tr: Translator, amod, elem: ET.Element, iloc,
             notes: list[str]) -> list[MappingEntry]:
    an = ctx.analyzer
    subs: dict[str, tuple[ET.Element, bool]] = {}
    for s in elem.findall("substs/Subst"):
        d = s.find("OpDeclNodeRef")
        name = an.tree.name(ref_uid(d)) if d is not None else None
        val = None
        for ch in s:
            if ch.tag != "OpDeclNodeRef":
                val = ch
        if name and val is not None:
            vloc = loc_of(val)
            subs[name] = (val, vloc is None or vloc == iloc)
    entries: list[MappingEntry] = []
    for kind, decls in (("variable", amod.variables), ("constant", amod.constants)):
        for decl in decls:
            name = decl.name
            if name not in subs:
                notes.append(f"No substitution was found for {kind} {name} of {amod.name}.")
                continue
            val, implicit = subs[name]
            if val.tag == "OpArgNode":
                arg = first_child(val.find("argument"))
                target = an.tree.name(ref_uid(arg)) if arg is not None else "?"
                entries.append(MappingEntry(name, kind, target or "?", implicit,
                                            Prose(f"the operator {{{{def:{target}}}}}", [], target or "")))
                continue
            text = name if implicit else an.elem_text(val)
            if implicit:
                impl_kind = "var" if kind == "variable" else "const"
                prose = Prose(f"the implementation's own {{{{{impl_kind}:{name}}}}} (same name)", [], name)
            else:
                prose = _explain(spec, tr, val)
            eff = an.eff(val, ROOT_ENV, NORMAL, False)
            entries.append(MappingEntry(
                abstract_name=name, kind=kind, tla=text, implicit=implicit, prose=prose,
                impl_variables=sorted(eff.mentioned()),
            ))
    return entries


def _explain(spec: SpecIR, tr: Translator, val: ET.Element) -> Prose:
    """English of a substituted expression; a reference to a definition explains its body."""
    an = tr.an
    if val.tag == "OpApplNode" and not operands(val):
        ref = operator_ref(val)
        if ref is not None and ref.tag == "UserDefinedOpKindRef" and not an.is_std(ref_uid(ref)) \
                and ref_uid(ref) in an.module_level_ops:
            name = an.tree.name(ref_uid(ref))
            body = explain_definition(spec, name)
            return Prose(f"{{{{def:{name}}}}}, which is: " + _lower_first(body.text), body.children,
                         an.elem_text(val), loc_of(val), body.fallback)
    return tr.prose(val)


def _lower_first(t: str) -> str:
    # generated sentences start with an English word ("A mapping", "If ..."); names are in markup
    return t[0].lower() + t[1:] if t and t[0].isupper() and (len(t) == 1 or not t[1].isupper()) else t


def _init_next(an, body: ET.Element, uids: dict[int, str]) -> tuple[str, str] | None:
    """``I /\\ [][N]_v /\\ ...`` (or ``[][N \\/ UNCHANGED w]_v``), I and N zero-argument names in ``uids``."""
    init = nxt = None
    for c in _conjuncts(an, body):
        r = operator_ref(c) if c.tag == "OpApplNode" else None
        if r is not None and ref_uid(r) in uids and not operands(c) and init is None:
            init = uids[ref_uid(r)]
            continue
        if an.appl_builtin(c) == "[]" and len(operands(c)) == 1 and an.appl_builtin(operands(c)[0]) == "$SquareAct":
            act = operands(operands(c)[0])[0]
            # exactly N, or N \/ UNCHANGED ... (a stutter, a no-op inside [..]_v)
            parts = [act]
            while any(an.appl_builtin(x) in ("\\lor", "$DisjList") for x in parts):
                parts = [y for x in parts for y in (operands(x) if an.appl_builtin(x) in ("\\lor", "$DisjList")
                                                     else [x])]
            named = []
            for x in parts:
                rr = operator_ref(x) if x.tag == "OpApplNode" else None
                if rr is not None and ref_uid(rr) in uids and not operands(x):
                    named.append(uids[ref_uid(rr)])
                elif an.appl_builtin(x) != "UNCHANGED":
                    named = []
                    break
            if len(named) == 1 and nxt is None:
                nxt = named[0]
    return (init, nxt) if init is not None and nxt is not None and init != nxt else None


def _claims(spec: SpecIR, ctx: AnalysisContext, inst, amod, ref: Refinement) -> list[int]:
    """Find Inst!X references (X temporal) and the implementation definitions making the claim.

    A claim may also restate the abstract spec: ``Inst!Init /\\ [][... \\/ Inst!Next]_v``; then
    ``abstract_spec`` is the abstract definition built from the same Init and Next (if any) and the
    uids of such restated claims are returned."""
    an = ctx.analyzer
    inst_uids: dict[int, str] = {}  # instance-derived uid -> abstract definition name (temporal)
    all_inst: dict[int, str] = {}  # every instance-derived uid -> abstract definition name
    for uid in an.module_level_ops:
        if an.instanced_from(uid) == inst.module and an.tree.loc(uid) == inst.loc:
            base = (an.tree.name(uid) or "").split("!")[-1]
            auid = _module_uid_by_name(an, amod.name, base)
            if auid is not None:
                all_inst[uid] = base
                if (an.tree.level(auid) or 0) == 3:
                    inst_uids[uid] = base
    claims: list[str] = []
    specs: list[str] = []
    restated: list[int] = []
    for uid, d in sorted(ctx.defs.items()):
        if an.instanced_from(uid) is not None:
            continue
        body = an.tree.body(uid)
        if body is None:
            continue
        refs = []
        for c in _conjuncts(an, body):
            r = operator_ref(c) if c.tag == "OpApplNode" else None
            if r is not None and ref_uid(r) in inst_uids and not operands(c):
                refs.append(inst_uids[ref_uid(r)])
        if refs and d.level == ir.Level.TEMPORAL and not d.params:
            claims.append(d.name)
            specs += refs
            continue
        ini_nxt = _init_next(an, body, all_inst) if d.level == ir.Level.TEMPORAL and not d.params else None
        if ini_nxt is not None:
            claims.append(d.name)
            restated.append(uid)
            matches = []
            for ad in amod.definitions:
                auid = _module_uid_by_name(an, amod.name, ad.name)
                abody = an.tree.body(auid) if auid is not None and ad.level == ir.Level.TEMPORAL else None
                if abody is not None:
                    own = {u: an.tree.name(u) or "" for u in an.module_level_ops
                           if an.instanced_from(u) is None and an.tree.loc(u) is not None}
                    if _init_next(an, abody, own) == ini_nxt:
                        matches.append(ad.name)
            if matches:
                specs.append("Spec" if "Spec" in matches else matches[0])
                ref.notes.append(f"{d.name} restates {inst.name or inst.module}!{ini_nxt[0]} and "
                                 f"{inst.name or inst.module}!{ini_nxt[1]} directly instead of naming "
                                 f"{inst.name or inst.module}!{specs[-1]}.")
            else:
                ref.notes.append(f"{d.name} is built from {inst.name or inst.module}!{ini_nxt[0]} and "
                                 f"{inst.name or inst.module}!{ini_nxt[1]}, but no definition of {amod.name} "
                                 "combines them the same way.")
            continue
        elif any(ref_uid(r) in inst_uids for r in body.iter("UserDefinedOpKindRef")):
            for r in body.iter("UserDefinedOpKindRef"):
                if ref_uid(r) in inst_uids:
                    specs.append(inst_uids[ref_uid(r)])
    ref.claim_definitions = sorted(set(claims))
    if specs:
        names = sorted(set(specs))
        # prefer the abstract module's main spec when several are referenced
        ref.abstract_spec = "Spec" if "Spec" in names else names[0]
        if len(names) > 1:
            ref.notes.append(f"Several behaviors of {amod.name} are referenced: {', '.join(names)}.")
    return restated


def _conjuncts(an, e: ET.Element) -> list[ET.Element]:
    if an.appl_builtin(e) in ("\\land", "$ConjList"):
        out = []
        for x in operands(e):
            out += _conjuncts(an, x)
        return out
    if e.tag == "LabelNode":
        b = first_child(e.find("body"))
        return _conjuncts(an, b) if b is not None else []
    return [e]


def _checked_by_cfg(spec: SpecIR, folder: str, ref: Refinement, visible: set[str]) -> list[str]:
    defined = {d.name for m in spec.modules.values() if m.name in visible for d in m.definitions}
    constants = {c.name for m in spec.modules.values() if m.name in visible for c in m.constants}
    names = set(ref.claim_definitions)
    if ref.instance_name and ref.abstract_spec:
        names.add(f"{ref.instance_name}!{ref.abstract_spec}")
    out = []
    for path in sorted(glob.glob(os.path.join(folder, "*.cfg"))):
        try:
            cfg, _ = read_cfg(path)
        except OSError:
            continue
        if not _cfg_fits(cfg, defined, constants):
            continue
        if names & set(cfg.properties):
            out.append(os.path.relpath(path, folder))
    return sorted(out)


def _checked_by_theorem(spec: SpecIR, ref: Refinement) -> list[str]:
    targets = list(ref.claim_definitions)
    if ref.abstract_spec:
        targets.append(f"{ref.instance_name}!{ref.abstract_spec}" if ref.instance_name else ref.abstract_spec)
    if not targets:
        return []
    pat = re.compile(r"=>\s*(?:" + "|".join(re.escape(t) for t in targets) + r")\s*$")
    texts: list[tuple[str, str]] = []
    for m in spec.modules.values():
        for t in m.theorems:
            texts.append((t.name or t.source.split("\n")[0], t.source))
    root = spec.modules.get(spec.root)
    if root is not None and root.path:
        from .proofs import find_proof_modules

        for p in find_proof_modules(root.path):
            if os.path.abspath(p) == os.path.abspath(root.path):
                continue
            try:
                with open(p, encoding="utf-8", errors="replace") as fh:
                    src = fh.read()
            except OSError:
                continue
            for m in re.finditer(r"^(?:THEOREM|LEMMA|PROPOSITION|COROLLARY)\s+(?:([A-Za-z0-9_]+)\s*==\s*)?(.*)$",
                                 src, re.MULTILINE):
                texts.append((m.group(1) or m.group(2).strip(), m.group(2)))
    out = []
    for name, text in texts:
        stmt = text
        mm = re.match(r"\s*(?:THEOREM|LEMMA|PROPOSITION|COROLLARY)\s+(?:[A-Za-z0-9_]+\s*==\s*)?(.*)", text)
        if mm:
            stmt = mm.group(1)
        stmt = " ".join(stmt.split("\n")[0].split())
        if pat.search(stmt):
            out.append(name)
    return sorted(set(out))


# --------------------------------------------------------------------------
# Reviewing the abstract spec on its own
# --------------------------------------------------------------------------


@dataclass
class InducedModel:
    """A model of the abstract spec with the implementation model's constant values.

    ``module_text`` is None when the cfg alone suffices (then check the abstract
    module directly with ``cfg_text``); otherwise it is a small module
    ``module_name`` that EXTENDS the abstract module and copies, verbatim, the
    definitions used by ``<-`` overrides (and the constants they need).
    """

    abstract_module: str
    module_name: str
    module_text: str | None
    cfg_text: str
    notes: list[str] = field(default_factory=list)


def induced_cfg(abstract_path: str, impl_spec: SpecIR) -> str | None:
    """cfg text checking the abstract spec alone with the implementation's constants.

    None when that needs definitions that only exist in the implementation (use
    :func:`induced_model` then) or when a constant cannot be written in a cfg.
    """
    im = induced_model(abstract_path, impl_spec)
    if im is None or im.module_text is not None:
        return None
    return im.cfg_text


def induced_model(abstract_path: str, impl_spec: SpecIR) -> InducedModel | None:
    """See :class:`InducedModel`.  Copies of definitions are only made when every
    definition they use either is copied too or exists in the abstract module with
    exactly the same body text; otherwise None (never a guess)."""
    model = impl_spec.model
    ctx = analysis_context(impl_spec)
    if model is None or ctx is None:
        return None
    an = ctx.analyzer
    apath = os.path.abspath(abstract_path)
    refs = [r for r in refinements(impl_spec) if r.abstract_path and os.path.abspath(r.abstract_path) == apath]
    if not refs:
        return None
    ref = refs[0]
    amod = impl_spec.modules[ref.abstract_module]
    a_defs = {d.name: d for d in amod.definitions}
    a_consts = {c.name for c in amod.constants}
    lines: list[str] = []
    copies: list[int] = []  # impl definition uids to copy (dependency order)
    extra_consts: list[str] = []
    notes: list[str] = []

    def need_def(uid: int, stack: tuple = ()) -> bool:
        if uid in copies or uid in stack:
            return True
        name = an.tree.name(uid) or ""
        d = ctx.defs.get(uid)
        if d is None:
            notes.append(f"{name} is not a plain definition of the model and cannot be copied.")
            return False
        if name in a_defs:
            if " ".join(a_defs[name].body_source.split()) == " ".join(d.body_source.split()):
                return True
            notes.append(f"{name} is defined differently in {amod.name} and in the model.")
            return False
        body = an.tree.body(uid)
        for r in (body.iter() if body is not None else []):
            if r.tag == "UserDefinedOpKindRef":
                u = ref_uid(r)
                if u is None or an.is_std(u) or u not in an.module_level_ops:
                    continue
                if not need_def(u, stack + (uid,)):
                    return False
            elif r.tag == "OpDeclNodeRef":
                u = ref_uid(r)
                kind = an.tree.decl_kind(u)
                cname = an.tree.name(u) or ""
                if kind == VARIABLE_KIND:
                    notes.append(f"{name} depends on the variable {cname}, so it cannot be a constant value.")
                    return False
                if kind == CONSTANT_KIND and cname not in a_consts and cname not in extra_consts:
                    if not need_const(cname, stack + (uid,)):
                        return False
        if uid not in copies:
            copies.append(uid)
        return True

    def need_const(cname: str, stack: tuple = ()) -> bool:
        if cname in model.constants:
            extra_consts.append(cname)
            lines.append(f"    {cname} = {model.constants[cname]}")
            return True
        if cname in model.overrides:
            target = model.overrides[cname].split()[-1]
            u = ctx.uid_of(target)
            if u is None or not need_def(u, stack):
                return False
            extra_consts.append(cname)
            lines.append(f"    {cname} <- {target}")
            return True
        notes.append(f"The model gives no value to {cname}.")
        return False

    for e in ref.mapping:
        if e.kind != "constant":
            continue
        name = e.abstract_name
        if e.implicit or e.tla == name:
            if name in model.constants:
                lines.append(f"    {name} = {model.constants[name]}")
                continue
            if name in model.overrides:
                target = model.overrides[name].split()[-1]
                if target in a_defs:
                    lines.append(f"    {name} <- {target}")
                    continue
                u = ctx.uid_of(target)
                if u is None or not need_def(u):
                    notes.append(f"{name} is replaced by {target}, which cannot be carried over.")
                    return None
                lines.append(f"    {name} <- {target}")
                continue
            notes.append(f"The model gives no value to {name}.")
            return None
        # explicit substitution by an expression of the model
        val = e.tla.strip()
        if re.fullmatch(r"-?\d+|\"[^\"]*\"|TRUE|FALSE", val):
            lines.append(f"    {name} = {val}")
        elif re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", val) and val in model.constants:
            lines.append(f"    {name} = {model.constants[val]}")
        else:
            u = ctx.uid_of(val) if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", val) else None
            if u is None or (an.tree.level(u) or 0) != 0 or not need_def(u):
                notes.append(f"{name} is substituted by {val}, which cannot be written in a configuration.")
                return None
            lines.append(f"    {name} <- {val}")
    spec_name = ref.abstract_spec or "Spec"
    cfg = "CONSTANTS\n" + "\n".join(lines) + f"\n\nSPECIFICATION {spec_name}\n"
    if not model.check_deadlock:
        cfg += "CHECK_DEADLOCK FALSE\n"
    if not copies and not extra_consts:
        return InducedModel(ref.abstract_module, ref.abstract_module, None, cfg, notes)
    std: list[str] = []
    for uid in copies:
        body = an.tree.body(uid)
        for r in (body.iter("UserDefinedOpKindRef") if body is not None else []):
            u = ref_uid(r)
            if u is not None and an.is_std(u):
                loc = an.tree.loc(u)
                if loc is not None and loc.file not in std and loc.file != "--TLA+ BUILTINS--":
                    std.append(loc.file)
    name = f"{ref.abstract_module}_Induced"
    text = [f"---- MODULE {name} ----",
            "\\* Generated by tlaviz: the abstract spec with the constants of the implementation model.",
            f"EXTENDS {', '.join([ref.abstract_module] + sorted(std))}"]
    if extra_consts:
        text.append("CONSTANTS " + ", ".join(extra_consts))
    for uid in copies:
        d = ctx.defs[uid]
        text.append("")
        text.append(d.source)
    text.append("====")
    return InducedModel(ref.abstract_module, name, "\n".join(text) + "\n", cfg, notes)


def write_induced_model(abstract_path: str, impl_spec: SpecIR, out_dir: str) -> tuple[str, str] | None:
    """Write the induced model into ``out_dir`` (with a copy of the abstract module).

    Returns ``(tla_path, cfg_path)`` to run TLC on, or None.
    """
    im = induced_model(abstract_path, impl_spec)
    if im is None:
        return None
    os.makedirs(out_dir, exist_ok=True)
    shutil.copy(abstract_path, os.path.join(out_dir, os.path.basename(abstract_path)))
    tla = os.path.join(out_dir, im.module_name + ".tla")
    if im.module_text is not None:
        with open(tla, "w", encoding="utf-8") as fh:
            fh.write(im.module_text)
    cfg = os.path.join(out_dir, im.module_name + ".cfg")
    with open(cfg, "w", encoding="utf-8") as fh:
        fh.write(im.cfg_text)
    return tla, cfg
