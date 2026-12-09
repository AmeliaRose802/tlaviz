"""Whiteboard view of a spec: actors, the state they own, message channels, steps.

Public API (see docs/architecture.md, "Design visualization")::

    design_model(spec) -> DesignModel
    trace_events(spec, design, trace) -> list[TraceEvent]

Everything is derived from SANY's semantic tree with fixed rules, and each
claim carries an ``evidence`` string (or a note when something could not be
determined).  Rules:

* **Function domains.**  A variable is "a function over D" when the type
  invariant says ``x \\in [D -> T]`` or, failing that, the initial predicate says
  ``x = [y \\in D |-> e]``.  D is identified by its *canonical text*: a constant
  name, or the body of a zero-argument definition (``ProcSet == {0, 1}`` and the
  literal ``{0, 1}`` are the same domain, named ``ProcSet``).
* **Actors.**  A function domain D is an actor when at least one action is
  performed by a member of D (see action roles).  Actors are ordered by where
  they are declared/defined.  ``members`` come from the cfg value of the
  constant, or from a literal set body of a definition.
* **Owner.**  A variable is owned by actor D when it is a function over D.
* **Channels.**  A variable whose type is a set of records/tuples
  (``x \\subseteq S`` / ``x \\in SUBSET S`` with S a record or tuple set, possibly
  through definitions and unions) such that some action adds elements
  (``x' = x \\cup ...`` anywhere in its right-hand side, e.g. in an IF branch)
  and some action takes an element out with ``\\E m \\in x`` (in its body, or in
  the enclosing quantifier of the next-state relation whose variable is passed
  to the action).  Removers use ``x' = x \\ ...``; receivers take an element and
  also change some other variable.
* **Action roles.**  The actor of an action is the owner of a variable it
  modifies at key ``k`` (``[x EXCEPT ![k] = ...]``) where ``k`` is one of the
  action's parameters, or a record field of one (``m.client``, also through LET
  shorthands and helper actions); otherwise, a parameter that ranges over an
  actor set in the next-state relation.  No actor -> kind ``"environment"``.
"""

from __future__ import annotations

import json
import re
import xml.etree.ElementTree as ET
from typing import Any

from . import ir
from .analyze import BOUND, ROOT_ENV, UNKNOWN, AnalysisContext, Analyzer, Env, analysis_context
from .english import Translator, _call_paths, _set_items, _visible_modules, variable_summaries
from .ir import SpecIR
from .review_types import (
    ActionRole,
    Actor,
    Change,
    Channel,
    DesignModel,
    Prose,
    StatePiece,
    TraceEvent,
)
from .sany import CONSTANT_KIND, VARIABLE_KIND, bound_groups, first_child, loc_of, operands, operator_ref, ref_uid
from .tlc_values import canonical_value, format_value

_CONJ = {"\\land", "$ConjList"}


def _norm(text: str) -> str:
    t = " ".join(text.split())
    while t.startswith("(") and t.endswith(")") and _balanced(t[1:-1]):
        t = t[1:-1].strip()
    return t


def _balanced(t: str) -> bool:
    depth = 0
    for ch in t:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


class _Designer:
    def __init__(self, spec: SpecIR, ctx: AnalysisContext):
        self.spec = spec
        self.ctx = ctx
        self.an: Analyzer = ctx.analyzer
        self.tr = Translator(ctx)
        self.notes: list[str] = []
        self.visible = _visible_modules(spec)
        self.defs = {d.name: (uid, d) for uid, d in sorted(ctx.defs.items())}
        self.variables = [v.name for m in spec.modules.values() if m.name in self.visible for v in m.variables]
        # canonical domain text -> display name (constant / definition name)
        self.domain_names: dict[str, str] = {}
        self.domain_pos: dict[str, tuple] = {}
        for m in spec.modules.values():
            if m.name not in self.visible:
                continue
            for c in m.constants:
                if c.arity == 0:
                    self.domain_names.setdefault(c.name, c.name)
                    self.domain_pos.setdefault(c.name, (c.loc.file, c.loc.line, c.loc.col))
            for d in m.definitions:
                if not d.params and d.level == ir.Level.CONSTANT:
                    uid = ctx.uid_of(d.name)
                    body = self.an.tree.body(uid) if uid is not None else None
                    if body is not None and self._is_set_expr(body):
                        key = _norm(self.an.elem_text(body))
                        self.domain_names.setdefault(key, d.name)
                        self.domain_names.setdefault(d.name, d.name)
                        self.domain_pos.setdefault(d.name, (d.loc.file, d.loc.line, d.loc.col))

    # -- helpers ---------------------------------------------------------------------
    def _is_set_expr(self, e: ET.Element) -> bool:
        name = self.an.appl_builtin(e)
        if name in ("$SetEnumerate", "\\union", "\\cup", "$SetOfAll", "$SubsetOf"):
            return True
        return False

    def domain_key(self, e: ET.Element) -> tuple[str, str]:
        """(canonical key, display name) of a domain expression."""
        an = self.an
        text = _norm(an.elem_text(e))
        if e.tag == "OpApplNode" and not operands(e):
            ref = operator_ref(e)
            if ref is not None and ref.tag == "UserDefinedOpKindRef" and not an.is_std(ref_uid(ref)):
                name = an.tree.name(ref_uid(ref)) or text
                body = an.tree.body(ref_uid(ref))
                if body is not None and self._is_set_expr(body):
                    return _norm(an.elem_text(body)), name
                return name, name
            if ref is not None and ref.tag == "OpDeclNodeRef" and an.tree.decl_kind(ref_uid(ref)) == CONSTANT_KIND:
                name = an.tree.name(ref_uid(ref)) or text
                return name, name
        return text, self.domain_names.get(text, text)

    def var_ref(self, e: ET.Element, env: Env = ROOT_ENV) -> str | None:
        return self.an.var_of(e, env)

    def resolve_def(self, e: ET.Element) -> ET.Element:
        """Follow zero-argument user definitions (``AckIds`` -> its body)."""
        an = self.an
        for _ in range(16):
            if e.tag == "OpApplNode" and not operands(e):
                ref = operator_ref(e)
                if ref is not None and ref.tag == "UserDefinedOpKindRef" and not an.is_std(ref_uid(ref)):
                    b = an.tree.body(ref_uid(ref))
                    if b is not None:
                        e = b
                        continue
            break
        return e

    # -- step 1: types / domains ---------------------------------------------------------
    def type_facts(self) -> tuple[dict[str, tuple[str, str, str]], dict[str, ET.Element]]:
        """var -> (domain key, domain name, evidence) and var -> element set S of ``x \\subseteq S``."""
        an = self.an
        fn_domain: dict[str, tuple[str, str, str]] = {}
        set_of: dict[str, ET.Element] = {}
        from .english import _action_conjuncts

        for name, (uid, d) in self.defs.items():
            if ir.ROLE_TYPE_INVARIANT not in d.roles:
                continue
            body = an.tree.body(uid)
            if body is None:
                continue
            for c in _action_conjuncts(an, body, []):
                nm = an.appl_builtin(c)
                ops = operands(c) if c.tag == "OpApplNode" else []
                if len(ops) != 2:
                    continue
                v = self.var_ref(ops[0])
                if v is None:
                    continue
                rhs = ops[1]
                if nm == "\\in":
                    rr = self.resolve_def(rhs)
                    if an.appl_builtin(rr) == "$SetOfFcns" and len(operands(rr)) == 2:
                        key, dname = self.domain_key(operands(rr)[0])
                        fn_domain.setdefault(v, (key, dname, f"{_norm(an.elem_text(c))} in {name}"))
                    elif an.appl_builtin(rr) == "SUBSET" and len(operands(rr)) == 1:
                        set_of.setdefault(v, operands(rr)[0])
                elif nm == "\\subseteq":
                    set_of.setdefault(v, rhs)
        init_conj: list[ET.Element] = []
        for src, _env in self.ctx.init_sources:
            for c in _action_conjuncts(an, src, []):
                ref = operator_ref(c) if c.tag == "OpApplNode" else None
                if ref is not None and ref.tag == "UserDefinedOpKindRef" and not operands(c) \
                        and not an.is_std(ref_uid(ref)) and an.tree.body(ref_uid(ref)) is not None:
                    init_conj += _action_conjuncts(an, an.tree.body(ref_uid(ref)), [])
                else:
                    init_conj.append(c)
        for c in init_conj:
            if True:
                if an.appl_builtin(c) != "=" or len(operands(c)) != 2:
                    continue
                v = self.var_ref(operands(c)[0])
                rhs = operands(c)[1]
                if v is None or v in fn_domain or an.appl_builtin(rhs) != "$FcnConstructor":
                    continue
                gs = bound_groups(rhs)
                if len(gs) == 1 and gs[0].domain is not None and len(gs[0].symbols) == 1:
                    key, dname = self.domain_key(gs[0].domain)
                    fn_domain[v] = (key, dname, f"{_norm(an.elem_text(c))} in the initial state")
        return fn_domain, set_of

    def record_fields(self, s: ET.Element, depth: int = 0) -> tuple[list[str], bool] | None:
        """Field names of a record/tuple set expression (through definitions and unions)."""
        an = self.an
        if depth > 8:
            return None
        s = self.resolve_def(s)
        name = an.appl_builtin(s)
        if name == "$SetOfRcds":
            return [p.findtext("StringValue") or "" for p in (operands(x)[0] for x in operands(s))], True
        if name == "$CartesianProd":
            return [], True
        if name in ("\\union", "\\cup"):
            out: list[str] = []
            any_ok = False
            for x in operands(s):
                r = self.record_fields(x, depth + 1)
                if r is None:
                    return None
                any_ok = any_ok or r[1]
                for f in r[0]:
                    if f not in out:
                        out.append(f)
            return out, any_ok
        return None

    # -- step 2: walking actions -----------------------------------------------------------
    def walk_action(self, uid: int) -> dict:
        """Facts about an action body: sends/removes per variable, EXCEPT keys, \\E bindings."""
        an = self.an
        params = an.tree.params(uid)
        env = ROOT_ENV.extend({p: UNKNOWN for p in params})
        facts = {"adds": set(), "removes": set(), "keys": [], "binds": set(), "reads": []}
        seen: set[int] = {uid}

        def walk(e: ET.Element, env: Env, depth: int) -> None:
            if depth > 40:
                return
            tag = e.tag
            if tag in ("LetInNode", "LabelNode"):
                b = first_child(e.find("body"))
                if b is not None:
                    walk(b, env, depth + 1)
                return
            if tag == "SubstInNode":
                b = first_child(e.find("body"))
                if b is not None:
                    walk(b, an.subst_env(e, env), depth + 1)
                return
            if tag != "OpApplNode":
                return
            name = an.appl_builtin(e)
            ops = operands(e)
            groups = bound_groups(e)
            if groups:
                if name in ("$BoundedExists",):
                    for g in groups:
                        if g.domain is not None:
                            for v in self.vars_in(g.domain, env):
                                facts["binds"].add(v)
                env = env.extend({s: BOUND for g in groups for s in g.symbols})
            if name == "=" and len(ops) == 2 and an.appl_builtin(ops[0]) == "'" and len(operands(ops[0])) == 1:
                x = self.var_ref(operands(ops[0])[0], env)
                if x is not None:
                    self.scan_rhs(ops[1], env, x, facts, depth)
                    walk(ops[1], env, depth + 1)  # reads inside the new value
                    return
            if name == "$FcnApply" and len(ops) == 2:
                x = self.var_ref(ops[0], env)
                if x is not None:
                    facts["reads"].append((x, self.key_path(ops[1], env)))
            ref = operator_ref(e)
            if ref is not None and ref.tag == "UserDefinedOpKindRef":
                u = ref_uid(ref)
                if u is not None and not an.is_std(u) and u not in seen:
                    seen.add(u)
                    b = an.tree.body(u)
                    if b is not None:
                        walk(b, an._bind_call(u, ops, env), depth + 1)
                    seen.discard(u)
                    return
            for o in ops:
                walk(o, env, depth + 1)
            for g in groups:
                if g.domain is not None:
                    walk(g.domain, env, depth + 1)

        body = an.tree.body(uid)
        if body is not None:
            walk(body, env, 0)
        facts["params"] = [an.tree.name(p) for p in params]
        facts["param_uids"] = params
        return facts

    def vars_in(self, e: ET.Element, env: Env) -> set[str]:
        out: set[str] = set()
        for n in e.iter("OpApplNode"):
            if not operands(n):
                v = self.var_ref(n, env)
                if v is not None:
                    out.add(v)
        return out

    def scan_rhs(self, e: ET.Element, env: Env, x: str, facts: dict, depth: int) -> None:
        """Patterns inside the right-hand side of ``x' = e`` (through IF/CASE branches)."""
        an = self.an
        if depth > 40 or e.tag != "OpApplNode":
            return
        name = an.appl_builtin(e)
        ops = operands(e)
        if name in ("\\union", "\\cup") and len(ops) == 2 and any(self.var_ref(o, env) == x for o in ops):
            facts["adds"].add(x)
        if name == "\\" and len(ops) == 2 and self.var_ref(ops[0], env) == x:
            facts["removes"].add(x)
        if name == "$Except" and ops and self.var_ref(ops[0], env) == x:
            for pair in ops[1:]:
                po = operands(pair)
                if len(po) == 2 and an.appl_builtin(po[0]) == "$Seq" and operands(po[0]):
                    k = self.key_path(operands(po[0])[0], env)
                    facts["keys"].append((x, k))
        if name in ("$IfThenElse", "$Case", "$Pair", "\\union", "\\cup", "\\"):
            for o in ops:
                self.scan_rhs(o, env, x, facts, depth + 1)

    def key_path(self, e: ET.Element, env: Env) -> tuple[str, ...] | None:
        """``("c",)`` for a parameter ``c``; ``("m", "client")`` for ``m.client`` (through LET)."""
        an = self.an
        e, env = an.resolve(e, env)
        if e.tag != "OpApplNode":
            return None
        if an.appl_builtin(e) == "$RcdSelect" and len(operands(e)) == 2:
            base = self.key_path(operands(e)[0], env)
            fld = operands(e)[1]
            if base is None or fld.tag != "StringNode":
                return None
            return base + (fld.findtext("StringValue") or "",)
        if operands(e):
            return None
        ref = operator_ref(e)
        if ref is not None and ref.tag == "FormalParamNodeRef":
            b = env.lookup(ref_uid(ref))
            if b is UNKNOWN:
                return (an.tree.name(ref_uid(ref)) or "?",)
        return None


def design_model(spec: SpecIR) -> DesignModel:
    """Actors, owned state, channels and action roles of ``spec`` (see module docstring)."""
    ctx = analysis_context(spec)
    dm = DesignModel()
    if ctx is None:
        dm.notes.append("The spec could not be analyzed, so no design picture is available.")
        return dm
    D = _Designer(spec, ctx)
    an = D.an
    fn_domain, set_of = D.type_facts()
    actions = [(uid, d) for uid, d in sorted(ctx.defs.items(), key=lambda t: (t[1].loc.file, t[1].loc.line))
               if ir.ROLE_ACTION in d.roles]
    facts = {d.name: D.walk_action(uid) for uid, d in actions}
    paths = _call_paths(spec)
    builder = ctx.builder

    # quantifier context from the Next tree: action -> [(bound name, domain element, call args)]
    qctx: dict[str, list[tuple[str, ET.Element, list[str]]]] = {}
    for _uid, d in actions:
        out = []
        for ancestors, node in paths.get(d.name, []):
            for anc in ancestors:
                if anc.kind != "exists" or builder is None or id(anc) not in builder.elem_of:
                    continue
                elem = builder.elem_of[id(anc)][0]
                for g in bound_groups(elem):
                    if g.domain is None:
                        continue
                    for s in g.symbols:
                        out.append((an.tree.name(s) or "?", g.domain, node.args))
        qctx[d.name] = out

    # ---- channels -----------------------------------------------------------------
    channels: list[Channel] = []
    for v in D.variables:
        s = set_of.get(v)
        if s is None:
            continue
        rf = D.record_fields(s)
        if rf is None:
            continue
        senders = [d.name for _u, d in actions if v in facts[d.name]["adds"]]
        removers = [d.name for _u, d in actions if v in facts[d.name]["removes"]]
        binders = []
        for _u, d in actions:
            bound = v in facts[d.name]["binds"]
            if not bound:
                for bname, dom, args in qctx[d.name]:
                    if v in D.vars_in(dom, ROOT_ENV) and any(
                            re.search(r"\b%s\b" % re.escape(bname), a) for a in args):
                        bound = True
                        break
            if bound:
                binders.append(d)
        if not senders or not binders:
            continue
        # a receiver takes an element and changes something besides removing elements from channels
        receivers = [d.name for d in binders
                     if set(d.vars_primed) - (facts[d.name]["removes"] - facts[d.name]["adds"])]
        removers += [d.name for d in binders if d.name not in removers and v in facts[d.name]["removes"]]
        fields = rf[0]
        shape_text = an.elem_text(s)
        shape = Prose("records with " + ", ".join(fields) if fields else "tuples", [], shape_text, loc_of(s))
        channels.append(Channel(
            variable=v, message_shape=shape, fields=fields, senders=sorted(set(senders)),
            receivers=sorted(set(receivers)), removers=sorted(set(removers)),
            evidence=f"{v} is a set of {'records' if fields else 'tuples'} ({_norm(shape_text)}); "
            f"{', '.join(sorted(set(senders)))} add to it; {', '.join(sorted({d.name for d in binders}))} take "
            f"an element with \\E ... \\in {v}",
        ))
    channel_vars = {c.variable for c in channels}

    # ---- action roles -------------------------------------------------------------------
    roles: list[ActionRole] = []
    used_domains: dict[str, tuple[str, str]] = {}  # key -> (name, evidence)
    # Possible actor sets: function domains that are declared constants, or that some
    # quantifier of the next-state relation ranges over (e.g. ProcSet via {0, 1}).
    quant_keys = {D.domain_key(dom)[0] for qs in qctx.values() for _b, dom, _a in qs}
    const_names = {c.name for m in spec.modules.values() if m.name in D.visible for c in m.constants}
    actor_like = {k for k, dname, _e in fn_domain.values() if dname in const_names or k in quant_keys}

    def keyed(pairs, verb):
        out = []
        for x, k in pairs:
            if k is None or x not in fn_domain or fn_domain[x][0] not in actor_like:
                continue
            key, dname, _ev = fn_domain[x]
            out.append((key, ".".join(k), f"{d.name} {verb} {x}[{'.'.join(k)}] and {x} is a function over {dname}"))
        return out

    for uid, d in actions:
        fa = facts[d.name]
        actor = actor_param = None
        cands = keyed(fa["keys"], "changes")
        uniq = sorted({(c[0], c[1]) for c in cands})
        if len(uniq) > 1:
            dm.notes.append(f"{d.name} changes state of several members ({', '.join(p for _k, p in uniq)}), so no "
                            "single actor is shown for it.")
        if not uniq:
            # no owned state written: whose owned state does it read, keyed by a parameter?
            cands = keyed(fa["reads"], "reads")
            uniq = sorted({(c[0], c[1]) for c in cands})
            if len(uniq) > 1:
                # a parameter that ranges over the actor set in the next-state relation decides
                qparams = set()
                for bname, dom, args in qctx[d.name]:
                    for pname, a in zip(fa["params"], args):
                        if " ".join(a.split()) == bname:
                            qparams.add((D.domain_key(dom)[0], pname))
                uniq = [u for u in uniq if u in qparams]
                cands = [c for c in cands if (c[0], c[1]) in uniq]
        if not uniq:
            # a parameter that ranges over a possible actor set in the next-state relation
            found = []
            for bname, dom, args in qctx[d.name]:
                key, dname = D.domain_key(dom)
                if key not in actor_like:
                    continue
                for pname, a in zip(fa["params"], args):
                    if " ".join(a.split()) == bname:
                        found.append((key, pname, f"{d.name}'s parameter {pname} ranges over {dname}"))
            cands = found
            uniq = sorted({(k, p) for k, p, _e in found})
        if len(uniq) == 1:
            actor, actor_param = uniq[0]
            ev = next(c[2] for c in cands if (c[0], c[1]) == uniq[0])
            used_domains.setdefault(actor, (D.domain_names.get(actor, actor), ev))
        role = ActionRole(
            action=d.name,
            actor=actor,
            actor_param=actor_param,
            sends=sorted(c.variable for c in channels if d.name in c.senders),
            receives=sorted(c.variable for c in channels if d.name in c.receivers),
            removes=sorted(c.variable for c in channels if d.name in c.removers),
            writes=sorted(set(d.vars_primed) - channel_vars),
            reads=sorted(d.vars_read),
            kind="step" if actor else "environment",
            actor_evidence=next(c[2] for c in cands if (c[0], c[1]) == uniq[0]) if actor else "",
        )
        roles.append(role)

    # ---- actors (named) ----------------------------------------------------------------------
    model = spec.model
    actors: list[Actor] = []
    for key, (dname, ev) in used_domains.items():
        members: list[str] = []
        if model is not None and dname in model.constants:
            members = _set_items(model.constants[dname]) or []
        else:
            uid = ctx.uid_of(dname)
            body = an.tree.body(uid) if uid is not None else None
            if body is not None and an.appl_builtin(body) == "$SetEnumerate":
                members = [_norm(an.elem_text(x)) for x in operands(body)]
            elif dname not in (model.constants if model else {}):
                dm.notes.append(f"The members of {dname} are not listed in the configuration.")
        actors.append(Actor(name=dname, members=members, evidence=ev))
    actors.sort(key=lambda a: D.domain_pos.get(a.name, ("~", 0, 0)))
    for r in roles:
        if r.actor is not None:
            r.actor = used_domains[r.actor][0]

    # ---- author annotations (\* @tlaviz actor: X / @tlaviz owner: X) win over inference ----------
    ANN = "author annotation (unverified)"
    var_ann: dict[str, str] = {}
    ann_order: list[tuple[tuple, str]] = []
    for m in spec.modules.values():
        if m.name not in D.visible:
            continue
        for v in m.variables:
            if v.owner_annotation:
                var_ann[v.name] = v.owner_annotation
                ann_order.append(((v.loc.file, v.loc.line, v.loc.col), v.owner_annotation))
    act_ann = {d.name: d.actor_annotation for _u, d in actions if d.actor_annotation}
    for _u, d in actions:
        if d.actor_annotation:
            ann_order.append(((d.loc.file, d.loc.line, d.loc.col), d.actor_annotation))
    for r in roles:
        a = act_ann.get(r.action)
        if a is None:
            continue
        if a.lower() == "none":
            r.actor, r.actor_param, r.kind = None, None, "environment"
        else:
            if r.actor != a:
                r.actor, r.actor_param = a, None
            r.kind = "step"
        r.actor_evidence = ANN
    set_names = const_names | set(D.domain_names.values())
    if var_ann or act_ann:
        known = {a.name for a in actors}
        for _pos, name in sorted(ann_order):
            if name.lower() == "none" or name in known:
                continue
            known.add(name)
            members: list[str] = []
            if name in set_names and model is not None and name in model.constants:
                members = _set_items(model.constants[name]) or []
            actors.append(Actor(name=name, members=members, evidence=ANN))
    actor_names = {a.name for a in actors}

    # ---- state pieces ----------------------------------------------------------------------
    vs = variable_summaries(spec)
    checked = set()
    if model is not None:
        checked = set(model.invariants) | set(model.properties)
    state: list[StatePiece] = []
    for v in D.variables:
        owner = None
        owner_ev = ""
        if v in var_ann:
            owner = None if var_ann[v].lower() == "none" else var_ann[v]
            owner_ev = ANN
        elif v in fn_domain:
            key, dname, fev = fn_domain[v]
            name = used_domains.get(key, (None,))[0]
            if name in actor_names:
                owner = name
                owner_ev = fev
        checked_by = sorted(
            d.name for _u, d in sorted(ctx.defs.items())
            if d.name in checked and ir.ROLE_TYPE_INVARIANT not in d.roles
            and v in set(d.vars_read) | set(d.vars_primed))
        s = vs.get(v)
        state.append(StatePiece(
            variable=v,
            owner=owner,
            type_prose=s.type_prose if s else None,
            checked_by=checked_by,
            modified_by=sorted(d.name for _u, d in actions if v in d.vars_primed),
            read_by=sorted(d.name for _u, d in actions if v in d.vars_read),
            is_channel=v in channel_vars,
            owner_evidence=owner_ev,
        ))
        if v not in fn_domain and v not in channel_vars and s is not None and s.type_prose is None:
            dm.notes.append(f"The type of {v} is not given by a type invariant.")
    if var_ann or act_ann:
        # inferred participants left with nothing to do or own after the annotations
        busy = {r.actor for r in roles} | {p.owner for p in state}
        actors = [a for a in actors if a.evidence == ANN or a.name in busy]
    dm.actors = actors
    dm.state = state
    dm.channels = channels
    dm.actions = roles
    dm.notes = sorted(set(dm.notes))
    return dm


# --------------------------------------------------------------------------
# Trace events
# --------------------------------------------------------------------------


def _ckey(v: Any) -> str:
    return json.dumps(canonical_value(v), sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def _keyed(v: Any) -> dict[str, tuple[str, Any]] | None:
    """canonical key -> (formatted key, value) for functions, records and sequences."""
    if not isinstance(v, dict):
        return None
    t = v.get("t")
    if t == "record":
        return {json.dumps(["f", n]): (n, x) for n, x in v["v"]}
    if t == "fn":
        return {_ckey(k): (format_value(k), x) for k, x in v["v"]}
    return None


def trace_events(spec: SpecIR, design: DesignModel, trace: list) -> list[TraceEvent]:
    """Design-level events for each step of ``trace`` (pure diffs of consecutive states).

    * Channel variables: elements added (``sent``) / removed (``taken``), compared
      in canonical form, in canonical order.
    * Function/record variables: one :class:`Change` per changed key (key
      formatted with :func:`tlaviz.tlc_values.format_value`); other variables: one
      Change with ``key=None``.
    * ``actor_instance``: the key shared by every keyed change of actor-owned
      variables (and the owner), when there is exactly one such key; otherwise None.
    """
    channels = {c.variable for c in design.channels}
    owners = {s.variable: s.owner for s in design.state if s.owner}
    events: list[TraceEvent] = []
    prev = None
    for st in trace:
        if getattr(st, "kind", "state") != "state":
            continue
        if prev is None:
            prev = st
            continue
        ev = TraceEvent(index=st.index, action=st.action)
        owned_keys: set[tuple[str, str]] = set()
        for var in sorted(set(prev.values) | set(st.values)):
            before, after = prev.values.get(var), st.values.get(var)
            if before is not None and after is not None and _ckey(before) == _ckey(after):
                continue
            if var in channels and isinstance(before, dict) and isinstance(after, dict) \
                    and before.get("t") == "set" and after.get("t") == "set":
                b = {_ckey(x): x for x in before["v"]}
                a = {_ckey(x): x for x in after["v"]}
                for k in sorted(set(a) - set(b)):
                    ev.sent.append((var, a[k]))
                for k in sorted(set(b) - set(a)):
                    ev.taken.append((var, b[k]))
                continue
            kb, ka = _keyed(before), _keyed(after)
            if kb is not None and ka is not None and before.get("t") == after.get("t"):
                for k in sorted(set(kb) | set(ka)):
                    xb = kb.get(k)
                    xa = ka.get(k)
                    if xb is not None and xa is not None and _ckey(xb[1]) == _ckey(xa[1]):
                        continue
                    label = (xa or xb)[0]
                    ev.changes.append(Change(var, label, xb[1] if xb else None, xa[1] if xa else None))
                    if var in owners:
                        owned_keys.add((owners[var], label))
                continue
            ev.changes.append(Change(var, None, before, after))
        if len(owned_keys) == 1:
            actor, inst = next(iter(owned_keys))
            ev.actor, ev.actor_instance = actor, inst
        events.append(ev)
        prev = st
    return events
