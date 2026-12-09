"""Rule-based TLA+ -> plain English (deterministic, no AI).

The translation walks SANY's semantic tree (via the analysis context attached
by :func:`tlaviz.analyze.analyze`), so operator precedence and name resolution
are exactly SANY's.  Every construct either has a fixed English rule or is
shown verbatim as code (``Prose.fallback = True``).  Sub-expressions are
parenthesized whenever English word order could otherwise be ambiguous.

Inline markup (see :mod:`tlaviz.review_types`): ``{{def:Name}}``,
``{{var:x}}``, ``{{const:C}}``, ``{{action:Name}}``, and backticks for code and
literal values.  Bound variables and operator parameters are shown as code
(```x```).

Public API (see docs/architecture.md, "Review mode")::

    explain_definition(spec, name) -> Prose
    explain_expression_at(spec, module, loc) -> Prose | None
    action_summaries(spec) -> dict[str, ActionSummary]
    variable_summaries(spec) -> dict[str, VariableSummary]
    model_scope(spec) -> list[Prose]
    invariant_conjuncts(spec, name) -> list[tuple[str, Prose]]
    implication_antecedents(spec, name) -> list[str]
    implication_antecedent_formulas(spec, name) -> list[tuple[str, str | None]]

Verbatim TLA+ returned for re-use by TLC (``invariant_conjuncts`` and the
antecedent functions) is *closed* and *layout-safe*: enclosing ``\\A x \\in S``
binders are re-attached, and a multi-line fragment is placed on its own lines
with its original absolute indentation so bulleted ``/\\`` lists stay aligned
wherever the text is spliced.
"""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET
from dataclasses import dataclass

from . import ir
from .analyze import (  # noqa: I001
    NORMAL,
    ROOT_ENV,
    UNCH,
    UNKNOWN,
    AnalysisContext,
    Analyzer,
    analysis_context,
)
from .ir import Definition, Loc, SpecIR
from .review_types import ActionSummary, Effect, Prose, VariableSummary
from .sany import (
    CONSTANT_KIND,
    VARIABLE_KIND,
    bound_groups,
    first_child,
    loc_of,
    operands,
    operator_ref,
    ref_uid,
)

# Phrase kinds (for deciding when to parenthesize).
ATOM = "atom"  # a single token, code, markup, f[x], r.f, call
PHRASE = "phrase"  # "the length of X", "the new value of X" ...
ARITH = "arith"  # arithmetic: a + b
INFIX = "infix"  # set / sequence operations read left to right: "A except B", "s with x appended"
REL = "rel"  # comparisons, membership
BOOL = "bool"  # and/or/not/implies, quantifiers, IF
OPEN = "open"  # noun phrase with an open tail ("... for each x in S", "... the value e"): parenthesized unless last

_CONJ = {"\\land", "$ConjList"}
_DISJ = {"\\lor", "$DisjList"}
_QUANTS = {"$BoundedForall", "$UnboundedForall", "$BoundedExists", "$UnboundedExists"}
# a structure is written as one sentence only when its rendered text is at most this long
FLAT_LIMIT = 140
_PATH_MARKUP_RE = re.compile(r"\{\{path:[a-z]+:[^|}]*\|(.*?)\}\}(?!\})")
_MARKUP_RE = re.compile(r"\{\{[a-z]+:([^}]*)\}\}")


def _top_level_comma(text: str) -> bool:
    """``text`` has a comma outside (), [] and {} (markup braces included)."""
    depth = 0
    for ch in text:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "," and depth <= 0:
            return True
    return False


def rendered_len(text: str) -> int:
    """Length of ``text`` as displayed: ``{{var:x}}`` shows as ``x``, backticks are not shown."""
    return len(_MARKUP_RE.sub(r"\1", _PATH_MARKUP_RE.sub(r"\1", text)).replace("`", ""))

_REL_WORDS = {
    "=": "equals",
    "/=": "does not equal",
    "<": "is less than",
    ">": "is greater than",
    "\\leq": "is at most",
    "\\geq": "is at least",
    "\\in": "is in",
    "\\notin": "is not in",
    "\\subseteq": "is a subset of",
}
_ARITH = {"+": "+", "-": "-", "*": "*", "%": "%", "\\div": "\\div", "^": "^"}


@dataclass
class Ph:
    text: str
    kind: str = ATOM
    fallback: bool = False


def _friendly(value: dict) -> str | None:
    """Display text of a literal from :func:`tlaviz.friendly.friendly_value`, when that module exists."""
    try:
        from .friendly import friendly_value  # type: ignore[import-not-found]
    except ImportError:
        return None
    try:
        out = friendly_value(value)
    except Exception:  # noqa: BLE001 - display helper; fall back to the TLA+ literal
        return None
    return out if isinstance(out, str) and out else None


def _code(text: str) -> str:
    return "`" + " ".join(text.split()) + "`"


def _cap(text: str) -> str:
    if text and text[0].islower():
        return text[0].upper() + text[1:]
    return text


def _join_list(items: list[str], word: str = "and") -> str:
    if len(items) <= 1:
        return "".join(items)
    if len(items) == 2:
        return f"{items[0]} {word} {items[1]}"
    return ", ".join(items[:-1]) + f", {word} " + items[-1]


class Translator:
    """Translates SANY expression trees into :class:`Prose` / inline phrases."""

    def __init__(self, ctx: AnalysisContext):
        self.ctx = ctx
        self.an: Analyzer = ctx.analyzer
        self.tree = self.an.tree
        self.let_names: set[int] = set()
        self.fcn_self: set[int | None] = set()  # f in  f[x \in S] == ... f[...] ...
        self._seq_vars: set[str] | None = None

    def seq_vars(self) -> set[str]:
        """Variables declared ``v \\in Seq(S)`` by a conjunct of a type invariant."""
        if self._seq_vars is None:
            out: set[str] = set()
            for uid, d in sorted(self.ctx.defs.items()):
                body = self.tree.body(uid) if ir.ROLE_TYPE_INVARIANT in d.roles else None
                for c in (_action_conjuncts(self.an, body, []) if body is not None else []):
                    ops = operands(c) if c.tag == "OpApplNode" else []
                    if self.an.appl_builtin(c) == "\\in" and len(ops) == 2 and _std_name(self.an, ops[1]) == "Seq":
                        v = self.an.var_of(ops[0], ROOT_ENV)
                        if v is not None:
                            out.add(v)
            self._seq_vars = out
        return self._seq_vars

    def param_uid(self, e: ET.Element) -> int | None:
        """UID of the bound symbol / parameter ``e`` refers to (a plain reference), else None."""
        if e.tag != "OpApplNode" or operands(e):
            return None
        ref = operator_ref(e)
        return ref_uid(ref) if ref is not None and ref.tag == "FormalParamNodeRef" else None

    # -- access paths: {{path:<kind>:<base>|f[a].x}} ----------------------------------
    def ident(self, e: ET.Element) -> tuple[str, str] | None:
        """(kind, name) of a plain reference to a variable/constant/definition/bound name."""
        if e.tag != "OpApplNode" or operands(e):
            return None
        ref = operator_ref(e)
        if ref is None:
            return None
        uid = ref_uid(ref)
        name = self.tree.name(uid)
        if not name:
            return None
        if ref.tag == "OpDeclNodeRef":
            kind = self.tree.decl_kind(uid)
            return ("var", name) if kind == VARIABLE_KIND else ("const", name) if kind == CONSTANT_KIND else None
        if ref.tag == "FormalParamNodeRef":
            return ("def", name) if uid in self.fcn_self else ("bound", name)
        if ref.tag == "UserDefinedOpKindRef" and uid in self.an.module_level_ops and not self.an.is_std(uid):
            return "def", name
        return None

    def index_text(self, e: ET.Element) -> str | None:
        """Compact text of an index: an identifier, a number/string literal, or a simple path."""
        if e.tag == "NumeralNode":
            return e.findtext("IntValue")
        if e.tag == "StringNode":
            t = self.tla(e)
            return t if t and not any(ch in t for ch in "|{}` ") else None
        idn = self.ident(e)
        if idn is not None:
            return idn[1]
        ref = operator_ref(e) if e.tag == "OpApplNode" and not operands(e) else None
        if ref is not None and ref.tag == "UserDefinedOpKindRef" and not self.an.is_std(ref_uid(ref)) \
                and not self.tree.params(ref_uid(ref)):
            return self.tree.name(ref_uid(ref)) or None  # a LET-defined name
        p = self.access_path(e)
        return p[2] if p is not None else None

    def access_path(self, e: ET.Element) -> tuple[str, str, str] | None:
        """(kind, base name, compact text) for ``f[a]``, ``r.x`` and chains with simple indices."""
        name = self.an.appl_builtin(e) if e.tag == "OpApplNode" else None
        ops = operands(e) if name else []
        if name == "$FcnApply" and len(ops) == 2:
            base = self.access_path(ops[0])
            if base is None:
                idn = self.ident(ops[0])
                base = (idn[0], idn[1], idn[1]) if idn is not None else None
            idx = self.index_text(ops[1])
            if base is None or idx is None:
                return None
            return base[0], base[1], f"{base[2]}[{idx}]"
        if name == "$RcdSelect" and len(ops) == 2 and ops[1].tag == "StringNode":
            base = self.access_path(ops[0])
            if base is None:
                idn = self.ident(ops[0])
                base = (idn[0], idn[1], idn[1]) if idn is not None else None
            field = ops[1].findtext("StringValue")
            if base is None or not field:
                return None
            return base[0], base[1], f"{base[2]}.{field}"
        return None

    def path_markup(self, e: ET.Element) -> str | None:
        p = self.access_path(e)
        return "{{path:%s:%s|%s}}" % p if p is not None else None

    def has_prime(self, e: ET.Element) -> bool:
        return any(n.tag == "OpApplNode" and self.an.appl_builtin(n) in ("'", "UNCHANGED") for n in e.iter())

    def same_fields(self, items: list[ET.Element]) -> tuple[ET.Element, ET.Element, list[str]] | None:
        """``e1.a = e2.a /\\ e1.b = e2.b ...`` -> (e1, e2, [a, b]) (exact shape, sides in either order)."""
        first: tuple[ET.Element, ET.Element] | None = None
        fields: list[str] = []
        for it in items:
            ops = operands(it) if it.tag == "OpApplNode" else []
            if self.an.appl_builtin(it) != "=" or len(ops) != 2 or self.has_prime(it):
                return None
            sides = []
            for o in ops:
                so = operands(o) if o.tag == "OpApplNode" else []
                if self.an.appl_builtin(o) != "$RcdSelect" or len(so) != 2 or so[1].tag != "StringNode":
                    return None
                sides.append((so[0], so[1].findtext("StringValue") or ""))
            (b1, f1), (b2, f2) = sides
            if f1 != f2 or not f1 or self.tla(b1) == self.tla(b2):
                return None
            if first is None:
                first = (b1, b2)
            elif {self.tla(b1), self.tla(b2)} != {self.tla(first[0]), self.tla(first[1])}:
                return None
            if f1 not in fields:
                fields.append(f1)
        if first is None:
            return None
        return first[0], first[1], fields

    def same_fields_ph(self, items: list[ET.Element]) -> Ph | None:
        sf = self.same_fields(items)
        if sf is None:
            return None
        x, y = self.ph(sf[0]), self.ph(sf[1])
        return Ph(f"{self.wrap(x, (ATOM, PHRASE))} and {self.wrap(y, (ATOM, PHRASE))} have the same "
                  f"{_join_list(sf[2])}", REL, x.fallback or y.fallback)

    def eventually_stops(self, e: ET.Element) -> Ph | None:
        """``\\A x \\in S : P ~> ~P`` (the same P, mentioning x) -> "Every x in S that is P eventually stops being P"."""
        gs = bound_groups(e)
        if len(gs) != 1 or len(gs[0].symbols) != 1 or gs[0].tuple or gs[0].domain is None or len(operands(e)) != 1:
            return None
        body = operands(e)[0]
        bo = operands(body) if body.tag == "OpApplNode" else []
        if self.an.appl_builtin(body) != "~>" or len(bo) != 2:
            return None
        neg = bo[1]
        no = operands(neg) if neg.tag == "OpApplNode" else []
        if self.an.appl_builtin(neg) != "\\lnot" or len(no) != 1 or self.tla(no[0]) != self.tla(bo[0]):
            return None
        x = gs[0].symbols[0]
        if not any(self.param_uid(n) == x for n in bo[0].iter() if n.tag == "OpApplNode"):
            return None
        d = self.ph(gs[0].domain)
        p = self.ph(bo[0], True)
        xs = _code(self.tree.name(x) or "?")
        dom = self.wrap(d, (ATOM, PHRASE))
        ref = operator_ref(bo[0]) if bo[0].tag == "OpApplNode" else None
        if p.kind == ATOM and ref is not None and ref.tag == "UserDefinedOpKindRef" and operands(bo[0]):
            return Ph(f"Every {xs} in {dom} that is {p.text} eventually stops being {p.text}", BOOL,
                      d.fallback or p.fallback)
        if p.kind == ATOM:
            return Ph(f"Every {xs} in {dom} for which {p.text} holds eventually stops satisfying {p.text}", BOOL,
                      d.fallback or p.fallback)
        ps = self.wrap(p, (ATOM, PHRASE, ARITH, INFIX, REL))
        return Ph(f"Every {xs} in {dom} for which {ps} eventually reaches a point where it is no longer true that {ps}", BOOL,
                  d.fallback or p.fallback)

    def uniqueness(self, e: ET.Element) -> tuple[str, ET.Element | None, bool] | None:
        """``\\A x, y \\in S : P => x = y``.

        Returns (lead, P-or-None, fallback): with P None the lead is the whole sentence
        ("No two different entries of f have the same a and b"); otherwise the lead is
        "There are no two different `x`, `y` in S such that" and P must follow."""
        if self.an.appl_builtin(e) != "$BoundedForall" or len(operands(e)) != 1:
            return None
        gs = bound_groups(e)
        syms: list[int] = []
        dom_text = None
        dom = None
        for g in gs:
            if g.tuple or g.domain is None:
                return None
            t = self.tla(g.domain)
            if dom_text is not None and t != dom_text:
                return None
            dom_text, dom = t, g.domain
            syms += list(g.symbols)
        if len(syms) != 2 or dom is None:
            return None
        body = operands(e)[0]
        while body.tag == "LabelNode":
            body = first_child(body.find("body"))
            if body is None:
                return None
        bo = operands(body) if body.tag == "OpApplNode" else []
        if self.an.appl_builtin(body) != "=>" or len(bo) != 2:
            return None
        eq = bo[1]
        eo = operands(eq) if eq.tag == "OpApplNode" else []
        if self.an.appl_builtin(eq) != "=" or len(eo) != 2 or {self.param_uid(eo[0]), self.param_uid(eo[1])} != set(syms):
            return None
        cond = bo[0]
        items = self.flat(cond, _CONJ) if self.an.appl_builtin(cond) in _CONJ else [cond]
        sf = self.same_fields(items)
        d = self.ph(dom)
        if sf is not None:
            fields = _join_list(sf[2])
            b1, b2 = sf[0], sf[1]
            if {self.param_uid(b1), self.param_uid(b2)} == set(syms):
                return (f"No two different elements of {self.wrap(d, (ATOM, PHRASE))} have the same {fields}",
                        None, d.fallback)
            o1 = operands(b1) if b1.tag == "OpApplNode" else []
            o2 = operands(b2) if b2.tag == "OpApplNode" else []
            if self.an.appl_builtin(b1) == "$FcnApply" == self.an.appl_builtin(b2) and len(o1) == 2 == len(o2) \
                    and self.tla(o1[0]) == self.tla(o2[0]) and not self.has_prime(o1[0]) \
                    and {self.param_uid(o1[1]), self.param_uid(o2[1])} == set(syms) \
                    and self.an.appl_builtin(dom) == "DOMAIN" and len(operands(dom)) == 1 \
                    and self.tla(operands(dom)[0]) == self.tla(o1[0]):
                f = self.ph(o1[0])
                return (f"No two different entries of {self.wrap(f, (ATOM, PHRASE))} have the same {fields}",
                        None, f.fallback)
        names = ", ".join(_code(self.tree.name(x) or "?") for x in syms)
        return f"There are no two different {names} in {self.wrap(d, (ATOM, PHRASE))} such that", cond, d.fallback

    # -- helpers -------------------------------------------------------------
    def tla(self, e: ET.Element) -> str:
        return self.an.elem_text(e)

    def fb(self, e: ET.Element) -> Ph:
        t = self.tla(e)
        return Ph(_code(t) if t else "`?`", ATOM, True)

    def wrap(self, p: Ph, allowed: tuple[str, ...]) -> str:
        return p.text if p.kind in allowed else f"({p.text})"

    def name_markup(self, uid: int | None, tag: str) -> str:
        name = self.tree.name(uid) or "?"
        if tag == "OpDeclNodeRef":
            kind = self.tree.decl_kind(uid)
            if kind == VARIABLE_KIND:
                return "{{var:%s}}" % name
            if kind == CONSTANT_KIND:
                return "{{const:%s}}" % name
            return _code(name)
        if tag == "UserDefinedOpKindRef":
            if uid in self.an.module_level_ops and not self.an.is_std(uid):
                return "{{def:%s}}" % name
            return _code(name)
        if tag == "FormalParamNodeRef" and uid in self.fcn_self:
            return "{{def:%s}}" % name
        return _code(name)

    # -- inline phrases --------------------------------------------------------
    def ph(self, e: ET.Element | None, formula: bool = False) -> Ph:
        if e is None:
            return Ph("`?`", ATOM, True)
        tag = e.tag
        if tag == "NumeralNode":
            fv = _friendly({"t": "int", "v": int(e.findtext("IntValue") or 0)})
            return Ph(_code(fv if fv is not None else (e.findtext("IntValue") or "?")))
        if tag == "StringNode":
            fv = _friendly({"t": "str", "v": e.findtext("StringValue") or ""})
            return Ph(_code(fv if fv is not None else (self.tla(e) or '"%s"' % (e.findtext("StringValue") or ""))))
        if tag == "DecimalNode":
            return Ph(_code(self.tla(e)))
        if tag == "AtNode":
            return Ph("its previous value", ATOM)
        if tag == "LabelNode":
            return self.ph(first_child(e.find("body")), formula)
        if tag == "LetInNode":
            body = self.ph(first_child(e.find("body")), formula)
            defs = self.let_defs(e)
            if not defs:
                return body
            return Ph(f"{body.text} (where {_join_list(defs)})", BOOL, body.fallback)
        if tag == "OpArgNode":
            ref = first_child(e.find("argument"))
            if ref is None:
                return self.fb(e)
            if self.tree.name(ref_uid(ref)) == "LAMBDA":
                return self.fb(e)
            return Ph(self.name_markup(ref_uid(ref), ref.tag))
        if tag != "OpApplNode":
            return self.fb(e)
        ref = operator_ref(e)
        if ref is None:
            return self.fb(e)
        args = operands(e)
        uid = ref_uid(ref)
        if ref.tag == "BuiltInKindRef":
            return self.builtin(self.an.builtin_name(ref) or "", e, args, formula)
        if ref.tag in ("OpDeclNodeRef", "FormalParamNodeRef") or (
            ref.tag == "UserDefinedOpKindRef" and not self.an.is_std(uid)
        ):
            name = self.name_markup(uid, ref.tag)
            if args:
                inner = [self.ph(a).text for a in args]
                p = Ph(f"{name}({', '.join(inner)})", ATOM, any(self.ph(a).fallback for a in args))
            else:
                p = Ph(name)
            if formula and ref.tag in ("OpDeclNodeRef", "FormalParamNodeRef") and not args:
                return Ph(f"{p.text} is true", REL)
            return p
        if ref.tag == "UserDefinedOpKindRef":
            return self.std_op(self.tree.name(uid) or "", e, args)
        return self.fb(e)

    def let_defs(self, e: ET.Element) -> list[str]:
        out = []
        od = e.find("opDefs")
        for r in (od if od is not None else []):
            if r.tag != "UserDefinedOpKindRef":
                continue
            u = ref_uid(r)
            name = self.tree.name(u) or "?"
            params = [self.tree.name(p) or "?" for p in self.tree.params(u)]
            head = name + (f"({', '.join(params)})" if params else "")
            body = self.tree.body(u)
            bp = self.ph(body) if body is not None else Ph("`?`", ATOM, True)
            out.append(f"{_code(head)} means {bp.text}")
        return out

    def std_op(self, name: str, e: ET.Element, args: list[ET.Element]) -> Ph:
        a = [self.ph(x) for x in args]
        fbk = any(x.fallback for x in a)
        pre = (ATOM, PHRASE)

        def w(i: int) -> str:
            return self.wrap(a[i], pre)

        if name in _ARITH and len(a) == 2:
            sym = _ARITH[name]
            return Ph(f"{self.wrap(a[0], (ATOM,))} {sym} {self.wrap(a[1], (ATOM,))}", ARITH, fbk)
        if name == "-." and len(a) == 1 and args[0].tag == "NumeralNode":
            return Ph(_code("-" + (args[0].findtext("IntValue") or "?")))
        if name == "-." and len(a) == 1:
            return Ph(f"-{self.wrap(a[0], (ATOM,))}", ARITH, fbk)
        if name in ("<", ">", "\\leq", "\\geq") and len(a) == 2:
            return Ph(f"{self.wrap(a[0], (ATOM, PHRASE, ARITH))} {_REL_WORDS[name]} "
                      f"{self.wrap(a[1], (ATOM, PHRASE, ARITH))}", REL, fbk)
        if name == ".." and len(a) == 2:
            return Ph(f"the numbers {w(0)} to {w(1)}", PHRASE, fbk)
        if name == "Nat" and not a:
            return Ph("natural numbers (0, 1, 2, …)", PHRASE)
        if name == "Int" and not a:
            return Ph("integers", PHRASE)
        if name == "Len" and len(a) == 1:
            return Ph(f"the length of {w(0)}", PHRASE, fbk)
        if name == "Append" and len(a) == 2:
            return Ph(f"{w(0)} with {w(1)} added at the end", INFIX, fbk)
        if name == "Head" and len(a) == 1:
            return Ph(f"the first item of {w(0)}", PHRASE, fbk)
        if name == "Tail" and len(a) == 1:
            return Ph(f"{w(0)} without its first item", INFIX, fbk)
        if name == "SubSeq" and len(a) == 3:
            return Ph(f"items {w(1)} to {w(2)} of {w(0)}", PHRASE, fbk)
        if name == "\\o" and len(a) == 2:
            l0, l1 = self.as_list(args[0]), self.as_list(args[1])
            return Ph(f"{self.wrap(l0, (ATOM, PHRASE))} followed by {self.wrap(l1, (ATOM, PHRASE))}", INFIX, fbk)
        if name == "Seq" and len(a) == 1:
            return Ph(f"lists of {w(0)}", PHRASE, fbk)
        if name == "Cardinality" and len(a) == 1 and self.an.appl_builtin(args[0]) == "$SubsetOf":
            sub = args[0]
            gs = bound_groups(sub)
            if len(gs) == 1 and len(gs[0].symbols) == 1 and gs[0].domain is not None and not gs[0].tuple \
                    and len(operands(sub)) == 1:
                x = _code(self.tree.name(gs[0].symbols[0]) or "?")
                d = self.ph(gs[0].domain)
                pr = self.ph(operands(sub)[0], True)
                return Ph(f"the number of {x} in {self.wrap(d, (ATOM, PHRASE))} where "
                          f"{self.wrap(pr, (ATOM, PHRASE, ARITH, INFIX, REL))}", OPEN, d.fallback or pr.fallback)
        if name == "Cardinality" and len(a) == 1:
            return Ph(f"the number of elements in {w(0)}", PHRASE, fbk)
        if name == ":>" and len(a) == 2:
            return Ph(f"the map {{ {a[0].text} → {a[1].text} }}", ATOM, fbk)
        if name == "@@" and len(a) == 2:
            return Ph(f"{w(0)} extended with {w(1)} (keys already in {w(0)} keep their values)", INFIX, fbk)
        if name == "IsFiniteSet" and len(a) == 1:
            return Ph(f"{w(0)} is finite", REL, fbk)
        return self.fb(e)

    def as_list(self, e: ET.Element) -> Ph:
        """A tuple literal used as a list (operand of ``\\o``): "the list [a, b]"."""
        if self.an.appl_builtin(e) == "$Tuple":
            ps = [self.ph(x) for x in operands(e)]
            if not ps:
                return Ph("an empty list")
            return Ph("the list [" + ", ".join(p.text for p in ps) + "]", ATOM, any(p.fallback for p in ps))
        return self.ph(e)

    def flat(self, e: ET.Element, names: set[str]) -> list[ET.Element]:
        out = []
        for a in operands(e):
            if self.an.appl_builtin(a) in names:
                out += self.flat(a, names)
            else:
                out.append(a)
        return out

    def bounds_phrase(self, e: ET.Element, rename: dict[str, str] | None = None,
                      skip: set | None = None) -> tuple[str, bool] | None:
        parts = []
        fbk = False
        for g in bound_groups(e):
            if skip and all(x in skip for x in g.symbols):
                continue
            names = [(rename or {}).get(self.tree.name(s) or "?", self.tree.name(s) or "?") for s in g.symbols]
            nm = ("<<" + ", ".join(names) + ">>") if g.tuple else ", ".join(names)
            if g.domain is None:
                parts.append(_code(nm))
            else:
                d = self.ph(g.domain)
                fbk = fbk or d.fallback
                parts.append(f"{_code(nm)} in {self.wrap(d, (ATOM, PHRASE))}")
        if not parts:
            return None
        return _join_list(parts), fbk

    def builtin(self, name: str, e: ET.Element, args: list[ET.Element], formula: bool) -> Ph:
        a = lambda i, f=False: self.ph(args[i], f)  # noqa: E731
        n = len(args)
        if name == "TRUE":
            return Ph("true")
        if name == "FALSE":
            return Ph("false")
        if name == "BOOLEAN":
            return Ph("true/false (boolean)", PHRASE)
        if name == "STRING":
            return Ph("strings", PHRASE)
        if name in _CONJ or name in _DISJ:
            items = self.flat(e, _CONJ if name in _CONJ else _DISJ)
            if name in _CONJ:
                sf = self.same_fields_ph(items)
                if sf is not None:
                    return sf
            ps = [self.ph(x, True) for x in items]
            word = "and" if name in _CONJ else "or"
            return Ph(_join_list([self.wrap(p, (ATOM, PHRASE, ARITH, INFIX, REL)) for p in ps], word), BOOL,
                      any(p.fallback for p in ps))
        if name == "\\lnot" and n == 1:
            x = a(0, False)
            if x.kind == ATOM and self.is_plain_ref(args[0]):
                return Ph(f"{x.text} is false", REL, x.fallback)
            y = a(0, True)
            return Ph(f"it is not true that {self.wrap(y, (ATOM, PHRASE, ARITH, INFIX, REL))}", BOOL, y.fallback)
        if name == "=>" and n == 2:
            x, y = a(0, True), a(1, True)
            return Ph(f"if {self.wrap(x, (ATOM, PHRASE, ARITH, INFIX, REL))}, then {self.wrap(y, (ATOM, PHRASE, ARITH, INFIX, REL))}",
                      BOOL, x.fallback or y.fallback)
        if name == "\\equiv" and n == 2:
            x, y = a(0, True), a(1, True)
            return Ph(f"{self.wrap(x, (ATOM, PHRASE, ARITH, INFIX, REL))} exactly when {self.wrap(y, (ATOM, PHRASE, ARITH, INFIX, REL))}",
                      BOOL, x.fallback or y.fallback)
        if name in ("=", "/=") and n == 2:
            for i, j in ((0, 1), (1, 0)):
                lit = self.an.appl_builtin(args[j]) if args[j].tag == "OpApplNode" else None
                if lit in ("TRUE", "FALSE") and not operands(args[j]):
                    x = a(i)
                    val = (lit == "TRUE") == (name == "=")
                    return Ph(f"{self.wrap(x, (ATOM, PHRASE))} is {'true' if val else 'false'}", REL, x.fallback)
            if name == "=":
                lhs = args[0]
                if self.an.appl_builtin(lhs) == "'" and len(operands(lhs)) == 1:
                    v = self.an.var_of(operands(lhs)[0], ROOT_ENV)
                    if v is not None and self.an.var_of(args[1], ROOT_ENV) == v:
                        return Ph("{{var:%s}} stays the same" % v, REL)
                    if v is not None and formula and self.an.appl_builtin(args[1]) == "$Except" \
                            and self.an.var_of(operands(args[1])[0], ROOT_ENV) == v:
                        effs = _effect_for(self, self.an, e)
                        if effs:
                            return Ph(_join_list([_lower(p.text) for _v, p in effs]), BOOL if len(effs) > 1 else REL,
                                      any(p.fallback for _v, p in effs))
                    if v is not None and formula:
                        idiom = _idiom(self, "{{var:%s}}" % v, lambda x: self.an.var_of(x, ROOT_ENV) == v, args[1])
                        if idiom is not None:
                            return idiom
            if name == "=":
                sf = self.same_fields_ph([e])
                if sf is not None:
                    return sf
            x, y = a(0), a(1)
            return Ph(f"{self.wrap(x, (ATOM, PHRASE, ARITH))} {_REL_WORDS[name]} {self.wrap(y, (ATOM, PHRASE, ARITH, OPEN))}",
                      REL, x.fallback or y.fallback)
        if name in ("\\in", "\\notin") and n == 2 and self.an.appl_builtin(args[1]) == "BOOLEAN":
            x = a(0)
            verb = "is" if name == "\\in" else "is not"
            return Ph(f"{self.wrap(x, (ATOM, PHRASE, ARITH, INFIX))} {verb} true or false", REL, x.fallback)
        if name in ("\\in", "\\subseteq") and n == 2:
            t = _member_noun(self, args[1]) if name == "\\in" else _set_of_noun(self, args[1])
            if t is not None:
                x = a(0)
                return Ph(f"{self.wrap(x, (ATOM, PHRASE, ARITH))} is {t.text}", REL, x.fallback or t.fallback)
        if name in ("\\in", "\\notin", "\\subseteq") and n == 2:
            x, y = a(0), a(1)
            return Ph(f"{self.wrap(x, (ATOM, PHRASE, ARITH))} {_REL_WORDS[name]} {self.wrap(y, (ATOM, PHRASE, OPEN))}",
                      REL, x.fallback or y.fallback)
        if name in ("\\union", "\\cup"):
            items = self.flat(e, {"\\union", "\\cup"})
            ps = [self.ph(x) for x in items]
            return Ph("everything in " + _join_list([self.wrap(p, (ATOM,)) for p in ps], "or"), INFIX,
                      any(p.fallback for p in ps))
        if name in ("\\intersect", "\\cap"):
            items = self.flat(e, {"\\intersect", "\\cap"})
            ps = [self.ph(x) for x in items]
            return Ph("the elements common to " + _join_list([self.wrap(p, (ATOM, PHRASE)) for p in ps]), INFIX,
                      any(p.fallback for p in ps))
        if name == "\\" and n == 2:
            x, y = a(0), a(1)
            return Ph(f"{self.wrap(x, (ATOM, PHRASE))} except {self.wrap(y, (ATOM, PHRASE))}", INFIX,
                      x.fallback or y.fallback)
        if name == "SUBSET" and n == 1:
            x = a(0)
            return Ph(f"sets of {self.wrap(x, (ATOM, PHRASE))}", PHRASE, x.fallback)
        if name == "UNION" and n == 1:
            inner = args[0]
            if self.an.appl_builtin(inner) == "$SetOfAll" and len(operands(inner)) == 1:
                # UNION {{e : y \in T} : x \in S} = the set of e for each x in S and y in T
                binders = []
                body = inner
                fbk = False
                while self.an.appl_builtin(body) == "$SetOfAll" and len(operands(body)) == 1:
                    bp = self.bounds_phrase(body)
                    if bp is None:
                        break
                    binders.append(bp[0])
                    fbk = fbk or bp[1]
                    body = operands(body)[0]
                if len(binders) >= 2:
                    e2 = self.ph(body)
                    return Ph(f"the set of {self.wrap(e2, (ATOM, PHRASE, ARITH, INFIX))} for each "
                              + _join_list(binders), OPEN, fbk or e2.fallback)
                bp = self.bounds_phrase(inner)
                if bp is not None:
                    e2 = self.ph(operands(inner)[0])
                    return Ph(f"everything in any of the sets {self.wrap(e2, (ATOM,))}, for each {bp[0]}", OPEN,
                              bp[1] or e2.fallback)
            x = a(0)
            return Ph(f"everything in any of the sets in {self.wrap(x, (ATOM, PHRASE))}", PHRASE, x.fallback)
        if name == "DOMAIN" and n == 1:
            x = a(0)
            v = self.an.var_of(args[0], ROOT_ENV) if self.is_plain_ref(args[0]) or args[0].tag == "OpApplNode" else None
            if v is not None and v in self.seq_vars() and x.text == "{{var:%s}}" % v:
                return Ph(f"the positions in {x.text}", PHRASE)
            return Ph(f"the keys of {self.wrap(x, (ATOM, PHRASE))}", PHRASE, x.fallback)
        if name in ("$FcnApply", "$RcdSelect") and n == 2:
            pm = self.path_markup(e)
            if pm is not None:
                return Ph(pm)
        if name == "$FcnApply" and n == 2:
            f, x = a(0), a(1)
            fe = args[0]
            if self.an.appl_builtin(fe) == "'" and len(operands(fe)) == 1 and "{{var:" not in x.text \
                    and "{{def:" not in x.text:
                inner = self.ph(operands(fe)[0])
                if inner.kind == ATOM:
                    # x'[i] with a constant index i is the new value of x[i].
                    return Ph(f"the new value of {inner.text}[{x.text}]", PHRASE, inner.fallback or x.fallback)
            ftext = f"({f.text})" if args[0].tag == "AtNode" else self.wrap(f, (ATOM,))
            return Ph(f"{ftext}[{x.text}]", ATOM, f.fallback or x.fallback)
        if name == "$RcdSelect" and n == 2:
            r = a(0)
            field = args[1].findtext("StringValue") if args[1].tag == "StringNode" else None
            if field is None:
                return self.fb(e)
            if r.kind == ATOM and r.text.startswith("`") and r.text.endswith("`") and r.text.count("`") == 2:
                return Ph(r.text[:-1] + "." + field + "`", ATOM, r.fallback)
            return Ph(f"{self.wrap(r, (ATOM,))}.{field}", ATOM, r.fallback)
        if name == "$SetEnumerate":
            if not args:
                return Ph("the empty set")
            ps = [self.ph(x) for x in args]
            inner = ", ".join(p.text for p in ps)
            if inner.startswith("{") or inner.endswith("}"):
                inner = " " + inner + " "  # keep set braces apart from {{markup}}
            return Ph("{" + inner + "}", ATOM, any(p.fallback for p in ps))
        if name == "$Tuple":
            if not args:
                return Ph("an empty list")
            ps = [self.ph(x) for x in args]
            if all(self.an.var_of(x, ROOT_ENV) for x in args):
                # a tuple of state variables (e.g. vars == <<x, y>>): just name them
                return Ph("the variables " + _join_list([p.text for p in ps]), PHRASE)
            if len(ps) == 2:
                return Ph("the pair (" + ", ".join(p.text for p in ps) + ")", ATOM, any(p.fallback for p in ps))
            return Ph("the list [" + ", ".join(p.text for p in ps) + "]", ATOM, any(p.fallback for p in ps))
        if name == "$RcdConstructor":
            fields = []
            fbk = False
            for pair in args:
                po = operands(pair)
                if len(po) != 2 or po[0].tag != "StringNode":
                    return self.fb(e)
                v = self.ph(po[1])
                fbk = fbk or v.fallback
                fields.append(f"{po[0].findtext('StringValue')}: {v.text}")
            return Ph("a record { " + ", ".join(fields) + " }", ATOM, fbk)
        if name == "$SetOfRcds":
            fields = []
            fbk = False
            for pair in args:
                po = operands(pair)
                if len(po) != 2 or po[0].tag != "StringNode":
                    return self.fb(e)
                v = self.ph(po[1])
                fbk = fbk or v.fallback
                fields.append(f"{po[0].findtext('StringValue')} from {self.wrap(v, (ATOM, PHRASE))}")
            return Ph(("records with fields " if len(fields) > 1 else "records with field ") + _join_list(fields),
                      PHRASE, fbk)
        if name == "$SetOfFcns" and n == 2:
            x, y = a(0), a(1)
            return Ph(f"maps from {self.wrap(x, (ATOM, PHRASE))} to {self.wrap(y, (ATOM, PHRASE))}", PHRASE,
                      x.fallback or y.fallback)
        if name == "$CartesianProd":
            ps = [self.ph(x) for x in args]
            return Ph("tuples from " + " × ".join(self.wrap(p, (ATOM, PHRASE)) for p in ps), PHRASE,
                      any(p.fallback for p in ps))
        if name in ("$RecursiveFcnSpec", "$NonRecursiveFcnSpec") and n == 1:
            # f[x \in S] == e : the function name refers to the definition itself
            bs = e.find("boundSymbols")
            if bs is not None:
                for ub in bs.findall("unbound"):
                    r = ub.find("FormalParamNodeRef")
                    if r is not None:
                        self.fcn_self.add(ref_uid(r))
            b = self.bounds_phrase(e, skip=self.fcn_self)
            body = a(0)
            if b is None:
                return self.fb(e)
            return Ph(f"a map that gives each {b[0]} the value "
                      f"{self.wrap(body, (ATOM, PHRASE, ARITH, INFIX, OPEN))}", OPEN, b[1] or body.fallback)
        if name == "$FcnConstructor" and n == 1:
            b = self.bounds_phrase(e)
            body = a(0)
            if b is None:
                return self.fb(e)
            return Ph(f"a map that gives each {b[0]} the value {self.wrap(body, (ATOM, PHRASE, ARITH, INFIX, OPEN))}", OPEN,
                      b[1] or body.fallback)
        if name == "$SetOfAll" and n == 1:
            b = self.bounds_phrase(e)
            body = a(0)
            if b is None:
                return self.fb(e)
            return Ph(f"the set of {self.wrap(body, (ATOM, PHRASE, ARITH, INFIX))} for each {b[0]}", OPEN,
                      b[1] or body.fallback)
        if name == "$SubsetOf" and n == 1:
            gs = bound_groups(e)
            if len(gs) != 1 or len(gs[0].symbols) != 1 or gs[0].domain is None or gs[0].tuple:
                return self.fb(e)
            x = _code(self.tree.name(gs[0].symbols[0]) or "?")
            d = self.ph(gs[0].domain)
            p = a(0, True)
            return Ph(f"the elements {x} of {self.wrap(d, (ATOM, PHRASE))} where {self.wrap(p, (ATOM, PHRASE, ARITH, INFIX, REL))}",
                      OPEN, d.fallback or p.fallback)
        if name in ("$BoundedChoose", "$UnboundedChoose") and n == 1:
            b = self.bounds_phrase(e)
            p = a(0, True)
            if b is None:
                return self.fb(e)
            return Ph(f"some {b[0]} such that {self.wrap(p, (ATOM, PHRASE, ARITH, INFIX, REL))} "
                      "(TLC picks one deterministically)", OPEN, b[1] or p.fallback)
        if name == "$BoundedForall" and n == 1:
            st = self.eventually_stops(e)
            if st is not None:
                return Ph(_lower(st.text), BOOL, st.fallback)
            u = self.uniqueness(e)
            if u is not None:
                if u[1] is None:
                    return Ph(_lower(u[0]), BOOL, u[2])
                p = self.ph(u[1], True)
                return Ph(f"{_lower(u[0])} {p.text}", BOOL, u[2] or p.fallback)
        if name in ("$BoundedForall", "$UnboundedForall", "$BoundedExists", "$UnboundedExists") and n == 1:
            b = self.bounds_phrase(e)
            p = a(0, True)
            if b is None:
                return self.fb(e)
            if "Forall" in name:
                return Ph(f"for every {b[0]}, {self.wrap(p, (ATOM, PHRASE, ARITH, INFIX, REL))}", BOOL, b[1] or p.fallback)
            return Ph(f"there is some {b[0]} such that {self.wrap(p, (ATOM, PHRASE, ARITH, INFIX, REL))}", BOOL,
                      b[1] or p.fallback)
        if name == "$IfThenElse" and n == 3:
            c, t, f = a(0, True), a(1, formula), a(2, formula)
            ok = (ATOM, PHRASE, ARITH, INFIX, REL)
            return Ph(f"if {self.wrap(c, ok)} then {self.wrap(t, ok)}, otherwise {self.wrap(f, ok)}", BOOL,
                      c.fallback or t.fallback or f.fallback)
        if name == "$Case":
            parts = []
            fbk = False
            ok = (ATOM, PHRASE, ARITH, INFIX, REL)
            for pair in args:
                po = operands(pair)
                if len(po) != 2:
                    return self.fb(e)
                v = self.ph(po[1], formula)
                fbk = fbk or v.fallback
                if _is_other(po[0]):
                    parts.append(f"otherwise {self.wrap(v, ok)}")
                else:
                    g = self.ph(po[0], True)
                    fbk = fbk or g.fallback
                    parts.append(f"{self.wrap(v, ok)} if {self.wrap(g, ok)}")
            return Ph("; ".join(parts), BOOL, fbk)
        if name == "$Except" and n >= 2:
            base = a(0)
            changes = []
            fbk = base.fallback
            for pair in args[1:]:
                po = operands(pair)
                if len(po) != 2 or self.an.appl_builtin(po[0]) != "$Seq":
                    return self.fb(e)
                path = ""
                for comp in operands(po[0]):
                    if comp.tag == "StringNode":
                        path += "." + (comp.findtext("StringValue") or "")
                    else:
                        cp = self.ph(comp)
                        fbk = fbk or cp.fallback
                        path += f"[{cp.text}]"
                v = self.ph(po[1])
                fbk = fbk or v.fallback
                changes.append(f"{self.wrap(base, (ATOM,))}{path} changed to {self.wrap(v, (ATOM, PHRASE, ARITH, INFIX))}")
            return Ph(f"{self.wrap(base, (ATOM,))} with " + _join_list(changes), INFIX, fbk)
        if name == "'" and n == 1:
            x = a(0)
            if formula and not self.is_plain_ref(args[0]):
                # a primed formula, e.g. Inv' : the formula holds after the step
                return Ph(f"{self.wrap(x, (ATOM,))} holds in the next state", REL, x.fallback)
            return Ph(f"the new value of {self.wrap(x, (ATOM,))}", PHRASE, x.fallback)
        if name == "UNCHANGED" and n == 1:
            vs = self.unchanged_vars(args[0])
            if vs is None:
                x = a(0)
                return Ph(f"{x.text} stays the same", REL, x.fallback)
            return Ph(f"{_join_list(['{{var:%s}}' % v for v in vs])} {'stays' if len(vs) == 1 else 'stay'} the same",
                      REL)
        if name == "ENABLED" and n == 1:
            x = a(0, True)
            return Ph(f"{self.wrap(x, (ATOM, PHRASE))} is currently possible", REL, x.fallback)
        if name == "$SquareAct" and n == 2:
            x, v = a(0, True), a(1)
            return Ph(f"every step is either {self.wrap(x, (ATOM, PHRASE))} or leaves {self.wrap(v, (ATOM, PHRASE))} "
                      "unchanged", BOOL, x.fallback or v.fallback)
        if name == "$AngleAct" and n == 2:
            x, v = a(0, True), a(1)
            return Ph(f"{self.wrap(x, (ATOM, PHRASE))} happens and changes {self.wrap(v, (ATOM, PHRASE))}", BOOL,
                      x.fallback or v.fallback)
        if name == "[]" and n == 1:
            inner = args[0]
            iname = self.an.appl_builtin(inner)
            if iname == "<>" and operands(inner):
                x = self.ph(operands(inner)[0], True)
                return Ph(f"{self.wrap(x, (ATOM, PHRASE, ARITH, INFIX, REL))} keeps holding again and again "
                          "(infinitely often)", BOOL, x.fallback)
            if iname == "$SquareAct":
                return a(0, True)
            x = a(0, True)
            return Ph(f"always, {self.wrap(x, (ATOM, PHRASE, ARITH, INFIX, REL))}", BOOL, x.fallback)
        if name == "<>" and n == 1:
            inner = args[0]
            if self.an.appl_builtin(inner) == "[]" and operands(inner):
                x = self.ph(operands(inner)[0], True)
                return Ph(f"eventually {self.wrap(x, (ATOM, PHRASE, ARITH, INFIX, REL))} holds forever", BOOL,
                          x.fallback)
            if self.an.appl_builtin(inner) == "\\lnot" and len(operands(inner)) == 1:
                x = self.ph(operands(inner)[0], True)
                return Ph(f"eventually {self.wrap(x, (ATOM, PHRASE, ARITH, INFIX, REL))} no longer holds", BOOL,
                          x.fallback)
            x = a(0, True)
            return Ph(f"eventually, {self.wrap(x, (ATOM, PHRASE, ARITH, INFIX, REL))}", BOOL, x.fallback)
        if name == "~>" and n == 2:
            x = a(0, True)
            ok = (ATOM, PHRASE, ARITH, INFIX, REL)
            lead = f"whenever {x.text} holds" if x.kind == ATOM else f"whenever {self.wrap(x, ok)}"
            q = args[1]
            if self.an.appl_builtin(q) == "\\lnot" and len(operands(q)) == 1:
                y = self.ph(operands(q)[0], True)
                return Ph(f"{lead}, eventually {self.wrap(y, ok)} no longer holds", BOOL, x.fallback or y.fallback)
            y = a(1, True)
            if y.kind == ATOM:
                return Ph(f"{lead}, {y.text} eventually holds", BOOL, x.fallback or y.fallback)
            return Ph(f"{lead}, eventually {self.wrap(y, ok)}", BOOL, x.fallback or y.fallback)
        if name in ("$WF", "$SF") and n == 2:
            x = a(1, True)
            xs = self.wrap(x, (ATOM, PHRASE))
            if name == "$WF":
                return Ph(f"if {xs} stays possible, it eventually happens", BOOL, x.fallback)
            return Ph(f"if {xs} is possible again and again, it eventually happens", BOOL, x.fallback)
        return self.fb(e)

    def is_plain_ref(self, e: ET.Element) -> bool:
        if e.tag != "OpApplNode" or operands(e):
            return False
        ref = operator_ref(e)
        return ref is not None and ref.tag in ("OpDeclNodeRef", "FormalParamNodeRef")

    def unchanged_vars(self, e: ET.Element) -> list[str] | None:
        eff = self.an.eff(e, ROOT_ENV, UNCH, False)
        if eff.uncertain or eff.opaque or eff.read or eff.primed:
            return None
        return sorted(eff.unchanged) or None

    # -- prose trees -----------------------------------------------------------
    def prose(self, e: ET.Element | None, formula: bool = False) -> Prose:
        """Prose for ``e``; ``formula`` = ``e`` is known to be in a true/false position."""
        if e is None:
            return Prose("`?`", fallback=True)
        tla = self.tla(e)
        loc = loc_of(e)
        tag = e.tag
        if tag == "LabelNode":
            return self.prose(first_child(e.find("body")), formula)
        if tag == "LetInNode":
            body = self.prose(first_child(e.find("body")), formula)
            defs = self.let_defs(e)
            kids = list(body.children)
            if defs:
                kids.append(Prose("where:", [Prose(d) for d in defs], role="let"))
            return Prose(body.text, kids, tla, loc, body.fallback, role=body.role)
        name = self.an.appl_builtin(e)
        args = operands(e) if tag == "OpApplNode" else []
        if name in _CONJ or name in _DISJ:
            items = self.flat(e, _CONJ if name in _CONJ else _DISJ)
            if len(items) > 1:
                flat = self.flat_sentence(e, name, items)
                if flat is not None:
                    return flat
                head = "All of the following hold:" if name in _CONJ else "At least one of the following holds:"
                return Prose(head, [self.prose(x, True) for x in items], tla, loc,
                             role="all" if name in _CONJ else "any")
        if name == "$BoundedForall" and len(args) == 1:
            st = self.eventually_stops(e)
            if st is not None:
                return Prose(st.text, [], tla, loc, st.fallback)
            u = self.uniqueness(e)
            if u is not None:
                if u[1] is None:
                    return Prose(u[0], [], tla, loc, u[2])
                body = self.prose(u[1], True)
                if not body.children and rendered_len(u[0] + " " + body.text) <= FLAT_LIMIT:
                    return Prose(f"{u[0]} {_lower(body.text)}", [], tla, loc, u[2] or body.fallback)
                return Prose(f"{u[0]}:", [body], tla, loc, u[2], role="forall")
        if name in _QUANTS and len(args) == 1:
            b = self.bounds_phrase(e)
            if b is not None:
                forall = "Forall" in name
                if forall:
                    filt = self.filtered_forall(e, b[0], args[0])
                    if filt is not None:
                        return Prose(filt.text, [], tla, loc, b[1] or filt.fallback)
                body = self.prose(args[0], True)
                lead = f"For every {b[0]}" if forall else f"There is some {b[0]} such that"
                if not body.children:
                    sep = ", " if forall else " "
                    tail = " holds" if self.ph(args[0], True).kind == ATOM else ""
                    return Prose(f"{lead}{sep}{_lower(body.text)}{tail}", [], tla, loc, b[1] or body.fallback)
                return Prose(f"{lead}:", [body], tla, loc, b[1], role="forall" if forall else "exists")
        if name == "=>" and len(args) == 2:
            flat = self.flat_implication(e, args[0], args[1])
            if flat is not None:
                return Prose(flat.text, [], tla, loc, flat.fallback)
            cond = self.prose(args[0], True)
            body = self.prose(args[1], True)
            return Prose("If", [cond, Prose("then", [body], role="then")], tla, loc, role="if")
        if name == "$IfThenElse" and len(args) == 3:
            p = self.ph(e, formula)
            if not p.fallback and rendered_len(p.text) <= FLAT_LIMIT and not self.nested(e):
                return Prose(_cap(p.text), [], tla, loc)
            kids = [self.prose(args[0], True),
                    Prose("then", [self.prose(args[1], formula)], role="then"),
                    Prose("otherwise", [self.prose(args[2], formula)], role="else")]
            return Prose("If", kids, tla, loc, role="if")
        if name == "$Case":
            p = self.ph(e, formula)
            if not p.fallback and rendered_len(p.text) <= FLAT_LIMIT and not self.nested(e):
                return Prose(_cap(p.text), [], tla, loc)
            kids = []
            for pair in args:
                po = operands(pair)
                if len(po) != 2:
                    return self.leaf(e, formula)
                if _is_other(po[0]):
                    kids.append(Prose("otherwise", [self.prose(po[1], formula)], role="else"))
                else:
                    kids.append(Prose("If", [self.prose(po[0], True),
                                             Prose("then", [self.prose(po[1], formula)], role="then")], role="if"))
            return Prose("The first matching case applies:", kids, tla, loc, role="case")
        if name == "\\lnot" and len(args) == 1:
            inner = args[0]
            iname = self.an.appl_builtin(inner)
            if iname in _CONJ or iname in _DISJ or iname in ("$BoundedExists", "$UnboundedExists"):
                p = self.ph(e, True)
                if rendered_len(p.text) > FLAT_LIMIT or self.nested(inner):
                    return Prose("It is not true that:", [self.prose(inner, True)], tla, loc, role="not")
        if name == "[]" and len(args) == 1 and self.an.appl_builtin(args[0]) not in ("<>", "$SquareAct"):
            body = self.prose(args[0], True)
            if body.children:
                return Prose("Always:", [body], tla, loc)
        return self.leaf(e, formula)

    # -- one-sentence forms --------------------------------------------------------
    def nested(self, e: ET.Element) -> bool:
        """``e`` contains (strictly below itself) a quantifier, IF or CASE."""
        for n in e.iter():
            if n is not e and n.tag == "OpApplNode" and self.an.appl_builtin(n) in _QUANTS | {"$IfThenElse", "$Case"}:
                return True
        return False

    def simple_items(self, items: list[ET.Element]) -> list[Ph] | None:
        """Phrases of ``items`` when each reads unambiguously inside an "A, B, and C" list."""
        ps = [self.ph(x, True) for x in items]
        for p in ps:
            if p.kind in (BOOL, OPEN) or p.fallback and "\n" in p.text:
                return None
            if " and " in p.text or " or " in p.text or _top_level_comma(p.text):
                return None
        return ps

    def flat_sentence(self, e: ET.Element, name: str, items: list[ET.Element]) -> Prose | None:
        if self.nested(e):
            return None
        if name in _CONJ:
            sf = self.same_fields_ph(items)
            if sf is not None and rendered_len(sf.text) <= FLAT_LIMIT:
                return Prose(_cap(sf.text), [], self.tla(e), loc_of(e), sf.fallback)
        ps = self.simple_items(items)
        if ps is None:
            return None
        if name in _CONJ:
            # "A, and B" / "A, B, and C": a list of statements (a bare true/false name gets "holds")
            texts = [p.text + " holds" if p.kind == ATOM else p.text for p in ps]
            text = (f"{texts[0]}, and {texts[1]}" if len(texts) == 2 else _join_list(texts))
        else:
            texts = [p.text for p in ps]
            text = "At least one of " + _join_list(texts, "or") + " holds"
        if rendered_len(text) > FLAT_LIMIT:
            return None
        return Prose(_cap(text), [], self.tla(e), loc_of(e), any(p.fallback for p in ps))

    def condition(self, c: ET.Element) -> Ph | None:
        """A condition that reads unambiguously after "If" / "with": one simple phrase or "A and B"."""
        if self.an.appl_builtin(c) in _CONJ:
            items = self.flat(c, _CONJ)
            sf = self.same_fields_ph(items)
            if sf is not None:
                return sf
            ps = self.simple_items(items)
            if ps is None or len(ps) > 3:
                return None
            return Ph(_join_list([p.text for p in ps]), BOOL, any(p.fallback for p in ps))
        p = self.ph(c, True)
        if p.kind in (BOOL, OPEN) or ", " in p.text and " if " in p.text:
            return None
        return Ph(p.text + " holds", REL, p.fallback) if p.kind == ATOM else p

    def consequence(self, q: ET.Element) -> Ph | None:
        p = self.ph(q, True)
        if p.kind == BOOL and self.an.appl_builtin(q) not in _CONJ:
            return None
        if p.kind == BOOL:
            items = self.flat(q, _CONJ)
            ps = self.simple_items(items)
            if ps is None:
                return None
            return Ph(_join_list([x.text + " holds" if x.kind == ATOM else x.text for x in ps]), BOOL,
                      any(x.fallback for x in ps))
        return Ph(p.text + " holds", REL, p.fallback) if p.kind == ATOM else p

    def flat_implication(self, e: ET.Element, c: ET.Element, q: ET.Element) -> Ph | None:
        """"If A and B, then C" for a short implication without nested quantifiers."""
        if self.nested(e):
            return None
        cp, qp = self.condition(c), self.consequence(q)
        if cp is None or qp is None:
            return None
        text = f"If {cp.text}, then {qp.text}"
        if rendered_len(text) > FLAT_LIMIT:
            return None
        return Ph(text, BOOL, cp.fallback or qp.fallback)

    def filtered_forall(self, e: ET.Element, bounds: str, body: ET.Element) -> Ph | None:
        """``\\A x \\in S : P => Q`` (P mentions x) -> "For every x in S where P: Q"."""
        while body.tag == "LabelNode":
            body = first_child(body.find("body"))
            if body is None:
                return None
        bo = operands(body) if body.tag == "OpApplNode" else []
        if self.an.appl_builtin(body) != "=>" or len(bo) != 2 or self.nested(body):
            return None
        syms = {s for g in bound_groups(e) for s in g.symbols}
        if not any(self.param_uid(n) in syms for n in bo[0].iter() if n.tag == "OpApplNode"):
            return None
        cp, qp = self.condition(bo[0]), self.consequence(bo[1])
        if cp is None or qp is None:
            return None
        text = f"For every {bounds} where {cp.text}: {qp.text}"
        if rendered_len(text) > FLAT_LIMIT:
            return None
        return Ph(text, BOOL, cp.fallback or qp.fallback)

    def leaf(self, e: ET.Element, formula: bool) -> Prose:
        p = self.ph(e, formula)
        return Prose(_cap(p.text), [], self.tla(e), loc_of(e), p.fallback)


def _is_other(e: ET.Element) -> bool:
    """The ``OTHER`` guard of a CASE (SANY encodes it as a location-less ``$Other`` string)."""
    if e.tag != "StringNode":
        return False
    return (e.text or "").strip() == "$Other" or (e.findtext("StringValue") or "") == "$Other"


def _lower(text: str) -> str:
    if len(text) > 1 and text[0].isupper() and text[1].islower():
        return text[0].lower() + text[1:]
    return text


# --------------------------------------------------------------------------
# Public API
# --------------------------------------------------------------------------


def _ctx_or_none(spec: SpecIR) -> AnalysisContext | None:
    return analysis_context(spec)


def _find_def(spec: SpecIR, name: str) -> tuple[AnalysisContext, int, Definition] | None:
    ctx = _ctx_or_none(spec)
    if ctx is None:
        return None
    uid = ctx.uid_of(name)
    if uid is None or uid not in ctx.defs:
        return None
    return ctx, uid, ctx.defs[uid]


def explain_definition(spec: SpecIR, name: str) -> Prose:
    """Plain-English explanation of the body of definition ``name``."""
    found = _find_def(spec, name)
    if found is None:
        return Prose(f"No definition named {_code(name)} was found.", fallback=True)
    ctx, uid, d = found
    tr = Translator(ctx)
    body = ctx.analyzer.tree.body(uid)
    if body is None:
        return Prose(_code(d.body_source), tla=d.body_source, loc=d.loc, fallback=True)
    return tr.prose(body)


_WORD_RE = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|[0-9]+")


def name_words(name: str) -> str:
    """``AtMostOnce`` -> "At most once", ``TypeOK`` -> "Type OK", ``no_data_lost`` -> "No data lost"."""
    words = _WORD_RE.findall(name)
    if not words:
        return name
    out = []
    for i, w in enumerate(words):
        if len(w) > 1 and w.isupper() or w.isdigit():
            out.append(w)
        else:
            out.append(w.capitalize() if i == 0 else w.lower())
    return " ".join(out)


_ABBREV_RE = re.compile(r"^([A-Z][A-Z0-9_-]+):\s+(\S.*)$")


_ENUM_MARKER_RE = re.compile(r"^\s*(?:\(\s*[0-9A-Za-z]{1,3}\s*\)|[0-9]{1,3}[.)]|[-*•])\s*")


def doc_title(defn: Definition) -> str | None:
    """First sentence of the author's doc comment (unverified), for card titles.

    A leading abbreviation label such as ``AMO:`` is dropped when a sentence of
    at least two words follows it (and that sentence is capitalised); otherwise
    the first sentence is returned verbatim."""
    # A leading list marker ("(1) Every ...", "2. Requests ...", "- ok") is not part of the description, but
    # only when a capitalised sentence follows it; "(1) and (2) together ..." refers to other items, so it is
    # kept verbatim.
    doc = (defn.doc or "").strip()
    m = _ENUM_MARKER_RE.match(doc)
    if m:
        rest = doc[m.end():].strip()
        if not rest or rest[0].isupper():
            doc = rest
    first = _first_sentence(doc) if doc else None
    if not first or len(re.findall(r"[A-Za-z]{2,}", first)) < 2:
        return None
    m = _ABBREV_RE.match(first)
    if m and len(m.group(2).split()) >= 2:
        rest = m.group(2)
        return rest[0].upper() + rest[1:]
    return first


def _refinement_headline(spec: SpecIR, name: str) -> str | None:
    """Sentence for a refinement claim such as ``RefinesX == Abstract!Spec`` (None if ``name`` is not one).

    States what the claim means and, from the mapping itself, how many of the simple spec's variables are
    computed from this model's state (a variable mapped to an expression that reads no state can never change)."""
    try:
        from .refinement import refinements
        refs = refinements(spec)
    except Exception:  # pragma: no cover - refinement analysis unavailable
        return None
    for r in refs:
        if name not in r.claim_definitions:
            continue
        variables = [m for m in r.mapping if m.kind == "variable"]
        sentence = (f"Every behavior of this model, seen through the mapping {{{{def:{r.instance_name}}}}}, is a "
                    f"behavior that the simpler spec {r.abstract_module} allows.") if r.instance_name else (
                    f"Every behavior of this model is a behavior that the simpler spec {r.abstract_module} allows.")
        frozen = [m for m in variables if not m.impl_variables]
        if variables and len(frozen) == len(variables):
            targets = sorted({" ".join(m.tla.split()) for m in frozen})
            what = f"`{targets[0]}`" if len(targets) == 1 else "expressions that read no state"
            sentence += (f" But all {len(variables)} of its variables are mapped to {what}, so under this mapping "
                         f"{r.abstract_module} can never change.")
        elif frozen:
            sentence += (f" {len(frozen)} of its {len(variables)} variables are mapped to expressions that read no "
                         f"state ({', '.join(m.abstract_name for m in frozen)}), so they can never change.")
        return sentence
    return None


def rule_headline(spec: SpecIR, name: str) -> str:
    """One plain-English sentence summarising rule ``name`` for card titles (markup allowed).

    The whole explanation when it is a single sentence of at most ``FLAT_LIMIT``
    displayed characters with no code fallback; otherwise the rule's name split
    into words ("At most once").  Never a truncated part of a longer explanation."""
    found = _find_def(spec, name)
    claim = _refinement_headline(spec, name) if found is not None else None
    if claim:
        return claim
    if found is not None and not found[2].params:
        p = explain_definition(spec, name)
        if not p.children and not p.fallback and rendered_len(p.text) <= FLAT_LIMIT:
            text = p.text.rstrip()
            return text if text.endswith((".", "?", "!")) else text + "."
    return name_words(name)


def explain_expression_at(spec: SpecIR, module: str, loc: Loc) -> Prose | None:
    """Explain the innermost expression whose location equals / contains ``loc``."""
    ctx = _ctx_or_none(spec)
    if ctx is None:
        return None
    for uid, d in sorted(ctx.defs.items()):
        if d.loc == loc:  # a whole definition
            return explain_definition(spec, d.name)
    best: ET.Element | None = None
    best_span = None
    for uid, d in sorted(ctx.defs.items()):
        if d.loc.file != module and spec.modules.get(module) is None:
            continue
        body = ctx.analyzer.tree.body(uid)
        if body is None:
            continue
        for n in body.iter():
            if n.tag not in ("OpApplNode", "LetInNode", "NumeralNode", "StringNode", "LabelNode"):
                continue
            nl = loc_of(n)
            if nl is None or nl.file != loc.file:
                continue
            if (nl.line, nl.col) <= (loc.line, loc.col) and (nl.end_line, nl.end_col) >= (loc.end_line, loc.end_col):
                span = (nl.end_line - nl.line, nl.end_col - nl.col if nl.end_line == nl.line else 10**6)
                if best_span is None or span < best_span:
                    best, best_span = n, span
    if best is None:
        return None
    return Translator(ctx).prose(best)


# -- verbatim helpers ---------------------------------------------------------


def _layout_safe(an: Analyzer, e: ET.Element) -> str:
    """Verbatim text of ``e``; multi-line text keeps its original absolute indentation."""
    loc = loc_of(e)
    if loc is None:
        return ""
    text = an.text(loc)
    if "\n" not in text:
        return text
    src = an.files.get(loc.file)
    prefix = ""
    if src is not None:
        line = src.line(loc.line)
        idx = src.index(loc.line, loc.col)
        prefix = "".join(ch if ch == "\t" else " " for ch in line[:idx])
    return prefix + text


def _bounds_text(an: Analyzer, e: ET.Element) -> str | None:
    """Verbatim ``x \\in S, y \\in T`` of a bounded quantifier, or None if not closable."""
    groups = bound_groups(e)
    if not groups or any(g.domain is None for g in groups):
        return None
    parts = []
    for g in groups:
        names = [an.tree.name(s) or "?" for s in g.symbols]
        dom = an.elem_text(g.domain)  # type: ignore[arg-type]
        if not dom or "\n" in dom:
            dom = " ".join(dom.split())
        if not dom:
            return None
        if g.tuple:
            parts.append(f"<<{', '.join(names)}>> \\in {dom}")
        else:
            parts.append(f"{', '.join(names)} \\in {dom}")
    return ", ".join(parts)


def _close(binders: list[str], body: str, quant: str) -> str:
    """``quant b1 : quant b2 : (body)`` with layout-safe multi-line bodies."""
    if "\n" in body:
        inner = "(\n" + body + "\n)"
    elif binders:
        inner = "(" + body + ")"
    else:
        inner = body
    for b in reversed(binders):
        inner = f"{quant} {b} : {inner}"
    return inner


def _invariant_body(spec: SpecIR, name: str):
    found = _find_def(spec, name)
    if found is None:
        return None
    ctx, uid, d = found
    body = ctx.analyzer.tree.body(uid)
    return (ctx, uid, d, body) if body is not None else None


def invariant_conjuncts(spec: SpecIR, name: str) -> list[tuple[str, Prose]]:
    """Top-level conjuncts of an invariant (also through ``\\A x \\in S :``), closed.

    A conjunct ``C`` found under ``\\A x \\in S :`` is returned as
    ``\\A x \\in S : (C)`` (valid since ``\\A`` distributes over ``/\\``), so
    every returned text is a closed state predicate in the root module's scope.
    The Prose explains the returned formula.  If the body has no conjunction,
    the single element is the whole body.
    """
    got = _invariant_body(spec, name)
    if got is None:
        return []
    ctx, _uid, _d, body = got
    an = ctx.analyzer
    tr = Translator(ctx)
    out: list[tuple[str, Prose]] = []

    def walk(e: ET.Element, binders: list[str], bound_prose: list[str]) -> None:
        nm = an.appl_builtin(e)
        if e.tag == "LabelNode":
            b = first_child(e.find("body"))
            if b is not None:
                walk(b, binders, bound_prose)
            return
        if nm in _CONJ:
            for x in tr.flat(e, _CONJ):
                walk(x, binders, bound_prose)
            return
        if nm == "$BoundedForall":
            bt = _bounds_text(an, e)
            bp = tr.bounds_phrase(e)
            ops = operands(e)
            if bt is not None and bp is not None and len(ops) == 1 and an.appl_builtin(ops[0]) in _CONJ | {"$BoundedForall"}:
                walk(ops[0], binders + [bt], bound_prose + [bp[0]])
                return
        text = _close(binders, _layout_safe(an, e), "\\A")
        p = tr.prose(e, True)
        for bp in reversed(bound_prose):
            if p.children:
                p = Prose(f"For every {bp}:", [p], text, role="forall")
            else:
                p = Prose(f"For every {bp}, {_lower(p.text)}", [], text, fallback=p.fallback)
        out.append((text, Prose(p.text, p.children, text, loc_of(e), p.fallback)))

    walk(body, [], [])
    return out


def implication_antecedent_formulas(spec: SpecIR, name: str) -> list[tuple[str, str | None]]:
    """``(A_verbatim, closed)`` for each implication ``A => B`` in an invariant.

    Implications are searched at the top level of the body, inside
    conjunctions, under bounded ``\\A`` and in the consequent ``B`` of another
    implication.  ``closed`` is a closed state predicate that is TRUE in a state
    exactly when the antecedent can be TRUE there for some values of the
    enclosing bound variables::

        \\A x \\in S : \\A y \\in T : (P => (A => B))
            -> antecedent of the inner =>:  \\E x \\in S : \\E y \\in T : ((P) /\\ (A))

    ``closed`` is None when the implication sits under any other binder
    (LET, unbounded quantifiers, CHOOSE, set constructors, ...) or when the
    invariant is not visible from the root module (defined in a module that
    is only INSTANCEd, or LOCAL).
    """
    got = _invariant_body(spec, name)
    if got is None:
        return []
    ctx, uid, d, body = got
    an = ctx.analyzer
    visible = ctx.scope.get(d.name) == uid and not d.local
    out: list[tuple[str, str | None]] = []

    def walk(e: ET.Element, binders: list[str] | None, ante: list[ET.Element]) -> None:
        nm = an.appl_builtin(e)
        if e.tag == "LabelNode":
            b = first_child(e.find("body"))
            if b is not None:
                walk(b, binders, ante)
            return
        if nm in _CONJ:
            for x in operands(e):
                walk(x, binders, ante)
            return
        if nm == "$BoundedForall":
            bt = _bounds_text(an, e)
            for x in operands(e):
                walk(x, (binders + [bt]) if (binders is not None and bt is not None) else None, ante)
            return
        if nm in ("$UnboundedForall",) or e.tag == "LetInNode":
            inner = operands(e) if e.tag == "OpApplNode" else [first_child(e.find("body"))]
            for x in inner:
                if x is not None:
                    walk(x, None, ante)
            return
        if nm == "=>":
            ops = operands(e)
            if len(ops) != 2:
                return
            a_text = an.elem_text(ops[0])
            closed = None
            if binders is not None and visible:
                parts = [_layout_safe(an, x) for x in ante + [ops[0]]]
                if len(parts) == 1:
                    conj = parts[0]
                else:
                    conj = " /\\ ".join("(" + (("\n" + p + "\n") if "\n" in p else p) + ")" for p in parts)
                closed = _close(binders, conj, "\\E")
            out.append((a_text, closed))
            walk(ops[1], binders, ante + [ops[0]])

    walk(body, [], [])
    return out


def implication_antecedents(spec: SpecIR, name: str) -> list[str]:
    """Closed antecedent formulas (see :func:`implication_antecedent_formulas`), skipping unclosable ones."""
    return [c for _a, c in implication_antecedent_formulas(spec, name) if c is not None]


# -- actions ----------------------------------------------------------------------


def _first_sentence(doc: str | None) -> str | None:
    if not doc:
        return None
    text = " ".join(doc.split())
    m = re.match(r"(.+?[.!?])(\s|$)", text)
    return m.group(1) if m else text


def _std_name(an: Analyzer, e: ET.Element) -> str | None:
    """Name of the standard-module operator applied by ``e`` (e.g. ``Append``, ``+``)."""
    if e.tag != "OpApplNode":
        return None
    ref = operator_ref(e)
    if ref is None or ref.tag != "UserDefinedOpKindRef" or not an.is_std(ref_uid(ref)):
        return None
    return an.tree.name(ref_uid(ref))


def _singleton(an: Analyzer, e: ET.Element) -> ET.Element | None:
    """``x`` if ``e`` is the set literal ``{x}``."""
    if an.appl_builtin(e) == "$SetEnumerate" and len(operands(e)) == 1:
        return operands(e)[0]
    return None


def _idiom(tr: Translator, target: str, is_base, rhs: ET.Element, chosen: set[str] = frozenset()) -> Ph | None:
    r"""Plain wording for ``target' = rhs`` when ``rhs`` has one of a few exact shapes.

    ``is_base(elem)`` tells whether ``elem`` is the old value of the target (the
    variable itself, or ``@`` inside EXCEPT).  Shapes (exact structural match on
    the SANY tree; anything else returns None so the caller uses generic wording):
    ``T \ {e}``, ``T \ S``, ``T \cup {e}``, ``T \cup S``, ``(T \ {a}) \cup {b}``,
    ``Append(T, e)``, ``Tail(T)``, ``T \o s``, ``T + k``, ``T - k``, ``TRUE``,
    ``FALSE``, ``{}``, ``<<>>``.  A value that is exactly a name in ``chosen``
    (variables picked by the action's enclosing \E) reads "the chosen `m`".
    """
    an = tr.an

    def item(e: ET.Element) -> tuple[str, bool]:
        p = tr.ph(e)
        text = tr.wrap(p, (ATOM, ARITH))
        if p.text in {"`%s`" % c for c in chosen}:
            text = "the chosen " + p.text
        return text, p.fallback

    def whole(e: ET.Element) -> tuple[str, bool]:
        p = tr.ph(e)
        return tr.wrap(p, (ATOM, PHRASE)), p.fallback

    name = an.appl_builtin(rhs)
    ops = operands(rhs) if rhs.tag == "OpApplNode" else []
    if name in ("TRUE", "FALSE") and not ops:
        return Ph(f"{target} becomes {name.lower()}", REL)
    if name == "$SetEnumerate" and not ops:
        return Ph(f"{target} becomes empty", REL)
    if name == "$Tuple" and not ops:
        return Ph(f"{target} becomes an empty list", REL)
    if name == "\\" and len(ops) == 2 and is_base(ops[0]):
        one = _singleton(an, ops[1])
        if one is not None:
            t, fb = item(one)
            return Ph(f"{t} is removed from {target}", REL, fb)
        t, fb = whole(ops[1])
        return Ph(f"everything in {t} is removed from {target}", REL, fb)
    if name in ("\\union", "\\cup") and len(ops) == 2:
        # (T \ {a}) \cup {b}
        left, right = ops
        if an.appl_builtin(left) == "\\" and len(operands(left)) == 2 and is_base(operands(left)[0]):
            a1 = _singleton(an, operands(left)[1])
            b1 = _singleton(an, right)
            if a1 is not None and b1 is not None:
                ta, fa = item(a1)
                tb, fb = item(b1)
                return Ph(f"{ta} is replaced by {tb} in {target}", REL, fa or fb)
        for base, other in ((left, right), (right, left)):
            if is_base(base):
                one = _singleton(an, other)
                if one is not None:
                    t, fb = item(one)
                    return Ph(f"{t} is added to {target}", REL, fb)
                t, fb = whole(other)
                return Ph(f"everything in {t} is added to {target}", REL, fb)
    std = _std_name(an, rhs)
    if std == "Append" and len(ops) == 2 and is_base(ops[0]):
        t, fb = item(ops[1])
        return Ph(f"{t} is added to the end of {target}", REL, fb)
    if std == "Tail" and len(ops) == 1 and is_base(ops[0]):
        return Ph(f"the first item is removed from {target}", REL)
    if std == "\\o" and len(ops) == 2 and is_base(ops[0]):
        lp = tr.as_list(ops[1])
        t, fb = tr.wrap(lp, (ATOM, PHRASE)), lp.fallback
        return Ph(f"{t} is added to the end of {target}", REL, fb)
    if std in ("+", "-") and len(ops) == 2 and is_base(ops[0]):
        t, fb = item(ops[1])
        return Ph(f"{target} {'increases' if std == '+' else 'decreases'} by {t}", REL, fb)
    return None


def _effect_for(tr: Translator, an: Analyzer, c: ET.Element,
                chosen: set[str] = frozenset()) -> list[tuple[str, Prose]] | None:
    r"""``x' = e`` / ``x' \\in S`` -> [(variable, prose)]; None if not that shape.

    ``[x EXCEPT ![a] = u, ![b] = w]`` gives one entry per update.
    """
    nm = an.appl_builtin(c)
    ops = operands(c) if c.tag == "OpApplNode" else []
    if nm not in ("=", "\\in") or len(ops) != 2:
        return None
    lhs = ops[0]
    if an.appl_builtin(lhs) != "'" or len(operands(lhs)) != 1:
        return None
    v = an.var_of(operands(lhs)[0], ROOT_ENV)
    if v is None:
        return None
    rhs = ops[1]
    var = "{{var:%s}}" % v
    tla = tr.tla(c)
    if nm == "\\in" and an.appl_builtin(rhs) == "BOOLEAN":
        return [(v, Prose(f"{var} becomes true or false", [], tla, loc_of(c)))]
    if nm == "\\in":
        p = tr.ph(rhs)
        return [(v, Prose(f"{var} becomes some value in {tr.wrap(p, (ATOM, PHRASE, OPEN))}", [], tla, loc_of(c),
                          p.fallback))]
    is_var = lambda e: an.var_of(e, ROOT_ENV) == v  # noqa: E731
    if an.appl_builtin(rhs) == "$Except" and is_var(operands(rhs)[0]):
        out = []
        for pair in operands(rhs)[1:]:
            po = operands(pair)
            if len(po) != 2 or an.appl_builtin(po[0]) != "$Seq":
                out = []
                break
            path = ""
            compact: str | None = v
            fbk = False
            for comp in operands(po[0]):
                if comp.tag == "StringNode":
                    path += "." + (comp.findtext("StringValue") or "")
                    compact = compact + "." + (comp.findtext("StringValue") or "") if compact else None
                else:
                    cp = tr.ph(comp)
                    fbk = fbk or cp.fallback
                    path += f"[{cp.text}]"
                    it = tr.index_text(comp)
                    compact = f"{compact}[{it}]" if compact and it is not None else None
            target = "{{path:var:%s|%s}}" % (v, compact) if compact is not None else var + path
            idiom = _idiom(tr, target, lambda e: e.tag == "AtNode", po[1], chosen)
            if idiom is not None:
                out.append((v, Prose(_cap(idiom.text), [], tr.tla(pair), loc_of(pair), fbk or idiom.fallback)))
                continue
            val = tr.ph(po[1])
            vt = tr.wrap(val, (ATOM, PHRASE, ARITH, INFIX, OPEN))
            if val.text in {"`%s`" % x for x in chosen}:
                vt = "the chosen " + val.text
            out.append((v, Prose(f"{target} becomes {vt}", [], tr.tla(pair), loc_of(pair), fbk or val.fallback)))
        if out:
            return out
    idiom = _idiom(tr, var, is_var, rhs, chosen)
    if idiom is not None:
        return [(v, Prose(_cap(idiom.text), [], tla, loc_of(c), idiom.fallback))]
    p = tr.ph(rhs)
    vt = tr.wrap(p, (ATOM, PHRASE, ARITH, INFIX, OPEN))
    if p.text in {"`%s`" % x for x in chosen}:
        vt = "the chosen " + p.text
    return [(v, Prose(f"{var} becomes {vt}", [], tla, loc_of(c), p.fallback))]


def _action_conjuncts(an: Analyzer, e: ET.Element, lets: list[ET.Element]) -> list[ET.Element]:
    tag = e.tag
    if tag == "LabelNode":
        b = first_child(e.find("body"))
        return _action_conjuncts(an, b, lets) if b is not None else []
    if tag == "LetInNode":
        lets.append(e)
        b = first_child(e.find("body"))
        return _action_conjuncts(an, b, lets) if b is not None else []
    if an.appl_builtin(e) in _CONJ:
        out = []
        for x in operands(e):
            out += _action_conjuncts(an, x, lets)
        return out
    return [e]


def action_summaries(spec: SpecIR) -> dict[str, ActionSummary]:
    """When/Then view of every definition with role ``action``.

    * ``when``: conjuncts of the action's own body (through ``/\\`` lists and LET)
      that neither prime nor UNCHANGE any variable, preceded by conditions that
      the Next relation puts next to the call (e.g. ``m.config > ... /\\ A(m)``).
    * ``then``: one Effect per conjunct ``x' = e`` / ``x' \\in S`` /
      ``x' = [x EXCEPT ...]``; ``x' = x`` and ``UNCHANGED`` go to ``unchanged``.
    * ``other``: conjuncts mixing conditions and changes (IF/CASE/\\E/calls of
      other actions), explained in English.
    * ``quantifiers``: the enclosing ``\\E`` of the Next relation at the first
      place the action is used, how its parameters are bound when the call
      passes something else than a same-named variable, and LET shorthands.
    """
    ctx = _ctx_or_none(spec)
    if ctx is None:
        return {}
    an = ctx.analyzer
    tr = Translator(ctx)
    paths = _call_paths(spec)
    out: dict[str, ActionSummary] = {}
    for uid, d in sorted(ctx.defs.items(), key=lambda t: (t[1].loc.file, t[1].loc.line, t[1].loc.col)):
        if ir.ROLE_ACTION not in d.roles:
            continue
        body = an.tree.body(uid)
        s = ActionSummary(name=d.name, params=[p.name for p in d.params], uncertain=d.uncertain)
        occ = paths.get(d.name, [])
        chosen: set[str] = set()  # parameters given a value picked by an enclosing \E of Next
        if occ:
            ancestors, node = occ[0]
            # \E m \in S : A(m) is the same as \E p \in S : A(p): show the parameter's own name
            # when the call passes a variable bound by the enclosing \E (and names don't clash).
            bound_names: set[str] = set()
            for anc in ancestors:
                elem = ctx.builder.elem_of.get(id(anc))[0] if ctx.builder and id(anc) in ctx.builder.elem_of else None
                if anc.kind == "exists" and elem is not None:
                    bound_names |= {an.tree.name(x) or "" for g in bound_groups(elem) for x in g.symbols}
            rename: dict[str, str] = {}
            for pname, arg in zip(s.params, node.args):
                if " ".join(arg.split()) in bound_names:
                    chosen.add(pname)
            for pname, arg in zip(s.params, node.args):
                a = " ".join(arg.split())
                if a in bound_names and a != pname and a not in rename:
                    rename[a] = pname
            targets = list(rename.values())
            ctx_guards = any(
                anc.kind == "and" and any(c.kind == "leaf" and not c.vars_primed and not c.vars_unchanged
                                          for c in anc.children)
                for anc in ancestors
            )
            if ctx_guards or len(set(targets)) != len(targets) or \
                    any(t in bound_names and t not in rename for t in targets):
                rename = {}  # keep the Next relation's names so the shown conditions stay consistent
            for anc, nxt in zip(ancestors, ancestors[1:] + [node]):
                if anc.kind == "exists":
                    elem = ctx.builder.elem_of.get(id(anc))[0] if ctx.builder and id(anc) in ctx.builder.elem_of else None
                    bp = tr.bounds_phrase(elem, rename) if elem is not None else None
                    if bp is not None:
                        s.quantifiers.append(Prose(f"for some {bp[0]}", [], f"\\E {anc.bounds}", anc.loc, bp[1]))
                    elif anc.bounds:
                        s.quantifiers.append(Prose(f"for some {_code(anc.bounds)}", [], anc.bounds, anc.loc, True))
                if anc.kind == "and":
                    for sib in anc.children:
                        if sib is nxt or sib.kind != "leaf":
                            continue
                        if sib.vars_primed or sib.vars_unchanged:
                            if not sib.vars_primed:
                                for v in sib.vars_unchanged:
                                    if v not in s.unchanged:
                                        s.unchanged.append(v)
                            continue
                        elem = ctx.builder.elem_of.get(id(sib))[0] if ctx.builder and id(sib) in ctx.builder.elem_of else None
                        if elem is not None:
                            s.when.append(tr.prose(elem, True))
            for pname, arg in zip(s.params, node.args):
                if " ".join(arg.split()) != pname and rename.get(" ".join(arg.split())) != pname:
                    s.quantifiers.append(Prose(f"where {_code(pname)} is {_code(arg)}", [], arg, node.loc))
            if len(occ) > 1:
                s.other.append(Prose(
                    f"This action is used in {len(occ)} places of the next-state relation; "
                    "conditions shown above come from the first one."))
        if body is not None:
            lets: list[ET.Element] = []
            for c in _action_conjuncts(an, body, lets):
                eff = an.eff(c, ROOT_ENV.extend({p: UNKNOWN for p in an.tree.params(uid)}), NORMAL, True)
                if not eff.primed and not eff.unchanged:
                    s.when.append(tr.prose(c, True))
                    continue
                if not eff.primed:
                    for v in sorted(eff.unchanged):
                        if v not in s.unchanged:
                            s.unchanged.append(v)
                    continue
                fe = _effect_for(tr, an, c, chosen)
                if fe is not None:
                    for var, pr in fe:
                        s.then.append(Effect(var, pr, pr.tla or tr.tla(c)))
                else:
                    s.other.append(tr.prose(c, True))
            for le in lets:
                for dtext in tr.let_defs(le):
                    s.quantifiers.append(Prose(f"where {dtext}", [], tr.tla(le).split(" IN")[0], loc_of(le)))
        s.unchanged = sorted(set(s.unchanged) - {e.variable for e in s.then})
        first = _first_sentence(d.doc)
        if first:
            s.summary = Prose(first, [], d.source, d.loc)
        else:
            changed = d.vars_primed
            if changed:
                s.summary = Prose("Changes " + _join_list(["{{var:%s}}" % v for v in changed]) + ".", [], d.source, d.loc)
            else:
                s.summary = Prose("Changes no variable.", [], d.source, d.loc)
        out[d.name] = s
    return out


def _call_paths(spec: SpecIR) -> dict[str, list[tuple[list[ir.ActionNode], ir.ActionNode]]]:
    out: dict[str, list] = {}

    def walk(n: ir.ActionNode, anc: list[ir.ActionNode]) -> None:
        if n.kind == "call" and n.name:
            out.setdefault(n.name, []).append((anc, n))
            base = n.name.split("!")[-1]
            if base != n.name:
                out.setdefault(base, []).append((anc, n))
        for c in n.children:
            walk(c, anc + [n])

    if spec.next_tree is not None:
        walk(spec.next_tree, [])
    return out


# -- variables ----------------------------------------------------------------------


def _ref_name(an: Analyzer, e: ET.Element) -> tuple[str, str] | None:
    """(kind, name) of a bare reference: ("const", C), ("def", D) or ("std", Nat)."""
    if e.tag != "OpApplNode" or operands(e):
        return None
    ref = operator_ref(e)
    if ref is None:
        return None
    uid = ref_uid(ref)
    if ref.tag == "OpDeclNodeRef" and an.tree.decl_kind(uid) == CONSTANT_KIND:
        return "const", an.tree.name(uid) or "?"
    if ref.tag == "UserDefinedOpKindRef":
        return ("std" if an.is_std(uid) else "def"), an.tree.name(uid) or "?"
    if ref.tag == "BuiltInKindRef":
        return "builtin", an.builtin_name(ref) or "?"
    return None


def _each(tr: Translator, d: ET.Element) -> str:
    """'each client' for a domain named like Clients; otherwise 'each element of D'."""
    rn = _ref_name(tr.an, d)
    if rn is not None and rn[0] in ("const", "def") and re.fullmatch(r"[A-Z][a-z]+s", rn[1]):
        return "each " + _noun(rn[1], 1)
    p = tr.ph(d)
    return "each element of " + tr.wrap(p, (ATOM, PHRASE))


def _an(text: str) -> str:
    """Indefinite article for the displayed ``text``."""
    shown = _MARKUP_RE.sub(r"\1", _PATH_MARKUP_RE.sub(r"\1", text)).lstrip("`")
    return "an" if shown[:1].lower() in "aeiou" and shown[:1] else "a"


def _set_name(tr: Translator, e: ET.Element) -> str | None:
    """Markup of a zero-argument constant / definition naming a set."""
    rn = _ref_name(tr.an, e)
    if rn is None or rn[0] not in ("const", "def") or operands(e):
        return None
    return "{{%s:%s}}" % rn


def _values_noun(tr: Translator, e: ET.Element) -> Ph | None:
    """Plural noun for the elements of a type-like set: "ValidSeq values", "natural numbers", ..."""
    an = tr.an
    nm = an.appl_builtin(e)
    std = _std_name(an, e)
    ops = operands(e) if e.tag == "OpApplNode" else []
    name = _set_name(tr, e)
    if name is not None:
        return Ph(f"{name} values", PHRASE)
    if std == "Nat" and not ops:
        return Ph("natural numbers", PHRASE)
    if std == "Int" and not ops:
        return Ph("integers", PHRASE)
    if nm == "STRING":
        return Ph("strings", PHRASE)
    if nm == "BOOLEAN":
        return Ph("booleans (true or false)", PHRASE)
    if nm == "$SetOfRcds":
        fields = [operands(p)[0].findtext("StringValue") for p in ops
                  if len(operands(p)) == 2 and operands(p)[0].tag == "StringNode"]
        if len(fields) != len(ops):
            return None
        return Ph(("records with fields " if len(fields) > 1 else "records with field ") + _join_list(fields), PHRASE)
    return None


def _set_of_noun(tr: Translator, e: ET.Element) -> Ph | None:
    v = _values_noun(tr, e)
    return Ph(f"a set of {v.text}", PHRASE, v.fallback) if v is not None else None


def _member_noun(tr: Translator, e: ET.Element, top: bool = True) -> Ph | None:
    """Noun phrase for "x is ..." when ``x \\in e`` and ``e`` is a type-like set (exact shapes only).

    ``top``: the whole right-hand side (a bare constant / definition set reads "one of S");
    inside a type (map values, union parts) it reads "an S value"."""
    an = tr.an
    nm = an.appl_builtin(e)
    std = _std_name(an, e)
    ops = operands(e) if e.tag == "OpApplNode" else []
    name = _set_name(tr, e)
    if name is not None:
        return Ph(f"one of {name}" if top else f"{_an(name)} {name} value", PHRASE)
    if nm == "$SetOfFcns" and len(ops) == 2:
        b = _member_noun(tr, ops[1], False)
        if b is None:
            return None
        dn = _set_name(tr, ops[0])
        if dn is not None:
            each = f"each member of {dn}"
        elif _std_name(an, ops[0]) == ".." and len(operands(ops[0])) == 2:
            lo, hi = tr.ph(operands(ops[0])[0]), tr.ph(operands(ops[0])[1])
            each = f"each number from {tr.wrap(lo, (ATOM, PHRASE))} to {tr.wrap(hi, (ATOM, PHRASE))}"
        else:
            d = tr.ph(ops[0])
            each = f"each element of {tr.wrap(d, (ATOM, PHRASE))}"
        return Ph(f"a map from {each} to {b.text}", PHRASE, b.fallback)
    if nm == "SUBSET" and len(ops) == 1:
        return _set_of_noun(tr, ops[0])
    if std == "Seq" and len(ops) == 1:
        v = _values_noun(tr, ops[0])
        return Ph(f"a list of {v.text}", PHRASE, v.fallback) if v is not None else None
    if nm == "$SetOfRcds":
        fields = []
        fbk = False
        for pair in ops:
            po = operands(pair)
            if len(po) != 2 or po[0].tag != "StringNode":
                return None
            t = _member_noun(tr, po[1], False)
            if t is None:
                return None
            fbk = fbk or t.fallback
            fields.append(f"{po[0].findtext('StringValue')} ({t.text})")
        return Ph(("a record with fields " if len(fields) > 1 else "a record with field ") + _join_list(fields),
                  PHRASE, fbk)
    if std == ".." and len(ops) == 2:
        lo, hi = tr.ph(ops[0]), tr.ph(ops[1])
        return Ph(f"a number from {tr.wrap(lo, (ATOM, PHRASE))} to {tr.wrap(hi, (ATOM, PHRASE))}", PHRASE,
                  lo.fallback or hi.fallback)
    if std == "Nat" and not ops:
        return Ph("a natural number (0, 1, 2, …)", PHRASE)
    if std == "Int" and not ops:
        return Ph("an integer", PHRASE)
    if nm == "BOOLEAN":
        return Ph("true or false", PHRASE)
    if nm == "STRING":
        return Ph("a string", PHRASE)
    if nm in ("\\union", "\\cup"):
        parts = []
        fbk = False
        for x in tr.flat(e, {"\\union", "\\cup"}):
            single = operands(x) if an.appl_builtin(x) == "$SetEnumerate" else None
            if single is not None and len(single) == 1:
                p = tr.ph(single[0])
            else:
                p = _member_noun(tr, x, False)
                if p is None:
                    return None
            fbk = fbk or p.fallback
            parts.append(p.text)
        return Ph(_join_list(parts, "or"), PHRASE, fbk)
    return None


def _type_phrase(tr: Translator, e: ET.Element) -> Ph:
    """'A value of this set' in developer words: a map from each X to ..., a list of ..., a set of ..."""
    an = tr.an
    nm = an.appl_builtin(e)
    ops = operands(e) if e.tag == "OpApplNode" else []
    if nm == "$SetOfFcns" and len(ops) == 2:
        b = _type_phrase(tr, ops[1])
        return Ph(f"a map from {_each(tr, ops[0])} to {b.text}", PHRASE, b.fallback)
    if nm == "SUBSET" and len(ops) == 1:
        a = tr.ph(ops[0])
        return Ph(f"a set of {tr.wrap(a, (ATOM, PHRASE))}", PHRASE, a.fallback)
    if nm == "BOOLEAN":
        return Ph("true/false", PHRASE)
    if nm == "STRING":
        return Ph("a string", PHRASE)
    if nm in ("\\union", "\\cup"):
        parts = []
        fbk = False
        for x in tr.flat(e, {"\\union", "\\cup"}):
            if an.appl_builtin(x) == "$SetEnumerate" and len(operands(x)) == 1:
                p = tr.ph(operands(x)[0])
            else:
                p = _type_phrase(tr, x)
            fbk = fbk or p.fallback
            parts.append(p.text)
        return Ph(_join_list(parts, "or"), PHRASE, fbk)
    if nm == "$SetOfRcds":
        fields = []
        fbk = False
        for pair in ops:
            po = operands(pair)
            if len(po) != 2 or po[0].tag != "StringNode":
                return tr.ph(e)
            t = _type_phrase(tr, po[1])
            fbk = fbk or t.fallback
            fields.append(f"{po[0].findtext('StringValue')} ({t.text})")
        return Ph("a record with fields " + _join_list(fields), PHRASE, fbk)
    if nm == "$SetEnumerate" and ops:
        ps = [tr.ph(x) for x in ops]
        return Ph("one of " + ", ".join(p.text for p in ps), PHRASE, any(p.fallback for p in ps))
    if e.tag == "OpApplNode" and not nm:
        ref = operator_ref(e)
        sname = an.tree.name(ref_uid(ref)) if ref is not None else None
        if ref is not None and ref.tag == "UserDefinedOpKindRef" and an.is_std(ref_uid(ref)):
            if sname == "Seq" and len(ops) == 1:
                a = tr.ph(ops[0])
                return Ph(f"a list of {tr.wrap(a, (ATOM, PHRASE))}", PHRASE, a.fallback)
            if sname == ".." and len(ops) == 2:
                a, b = tr.ph(ops[0]), tr.ph(ops[1])
                return Ph(f"a number from {tr.wrap(a, (ATOM, PHRASE))} to {tr.wrap(b, (ATOM, PHRASE))}", PHRASE,
                          a.fallback or b.fallback)
            if sname == "Nat" and not ops:
                return Ph("a number (0, 1, 2, …)", PHRASE)
            if sname == "Int" and not ops:
                return Ph("an integer", PHRASE)
    p = tr.ph(e)
    return Ph(f"a value in {tr.wrap(p, (ATOM, PHRASE))}", PHRASE, p.fallback)


_SHORT_TAG = 14


def type_tag(tr: Translator, e: ET.Element, depth: int = 0) -> str | None:
    r"""Developer-style tag for the *set* ``e`` used as a type, e.g. ``[Clients -> Nat]`` ->
    ``Map<Clients, number>``.  Only fixed shapes; anything else is None (never guessed).

    ``[D -> R]`` Map<D, R>; ``SUBSET S`` Set<S>; ``Seq(S)`` List<S>; ``a..b`` "number (a..b)";
    ``Nat`` "number (≥ 0)"; ``Int`` "number"; ``BOOLEAN`` "boolean"; ``STRING`` "string";
    ``{"a", "b"}`` ``"a" | "b"``; ``{C}`` / ``C`` for constants: the name; ``A \cup B`` ``A | B``;
    ``[a : S, b : T]`` ``{a, b}`` (``{a: S, b: T}`` when every field type is short); a definition
    whose body is a number range / Nat / Int / BOOLEAN: that tag, other definitions: their name.
    """
    an = tr.an
    if depth > 8:
        return None
    nm = an.appl_builtin(e)
    ops = operands(e) if e.tag == "OpApplNode" else []
    if nm == "$SetOfFcns" and len(ops) == 2:
        d, r = _domain_tag(tr, ops[0], depth), type_tag(tr, ops[1], depth + 1)
        return f"Map<{d}, {r}>" if d and r else None
    if nm == "SUBSET" and len(ops) == 1:
        t = type_tag(tr, ops[0], depth + 1)
        return f"Set<{t}>" if t else None
    if nm == "BOOLEAN":
        return "boolean"
    if nm == "STRING":
        return "string"
    if nm in ("\\union", "\\cup"):
        parts = [type_tag(tr, x, depth + 1) for x in tr.flat(e, {"\\union", "\\cup"})]
        return " | ".join(parts) if parts and all(parts) else None
    if nm == "$SetEnumerate" and ops:
        out = []
        for x in ops:
            if x.tag == "StringNode":
                out.append('"%s"' % (x.findtext("StringValue") or ""))
                continue
            rn = _ref_name(an, x)
            if rn is not None and rn[0] == "const":
                out.append(rn[1])
                continue
            if x.tag == "NumeralNode":
                out.append(x.findtext("IntValue") or "?")
                continue
            if _std_name(an, x) == "-." and operands(x) and operands(x)[0].tag == "NumeralNode":
                out.append("-" + (operands(x)[0].findtext("IntValue") or "?"))
                continue
            return None
        return " | ".join(out)
    if nm == "$SetOfRcds":
        names, types = [], []
        for pair in ops:
            po = operands(pair)
            if len(po) != 2 or po[0].tag != "StringNode":
                return None
            names.append(po[0].findtext("StringValue") or "")
            types.append(type_tag(tr, po[1], depth + 1))
        if all(t and len(t) <= _SHORT_TAG for t in types):
            return "{" + ", ".join(f"{n}: {t}" for n, t in zip(names, types)) + "}"
        return "{" + ", ".join(names) + "}"
    rn = _ref_name(an, e)
    if rn is not None:
        kind, name = rn
        if kind == "const":
            return name
        if kind == "std":
            return {"Nat": "number (≥ 0)", "Int": "number"}.get(name)
        if kind == "def":
            body = an.tree.body(ref_uid(operator_ref(e)))
            if body is not None and (an.appl_builtin(body) in ("BOOLEAN", "STRING")
                                     or _std_name(an, body) in ("..", "Nat", "Int")):
                return type_tag(tr, body, depth + 1)
            return name
        return None
    std = _std_name(an, e)
    if std == "Seq" and len(ops) == 1:
        t = type_tag(tr, ops[0], depth + 1)
        return f"List<{t}>" if t else None
    if std == ".." and len(ops) == 2:
        lo, hi = (" ".join(an.elem_text(x).split()) for x in ops)
        return f"number ({lo}..{hi})" if lo and hi else None
    return None


def _domain_tag(tr: Translator, d: ET.Element, depth: int) -> str | None:
    rn = _ref_name(tr.an, d)
    if rn is not None and rn[0] in ("const", "def"):
        return rn[1]  # name the key set (Clients, RequestIds, ...)
    return type_tag(tr, d, depth + 1)


def _visible_modules(spec: SpecIR) -> set[str]:
    """The root module and the user modules it EXTENDS (transitively)."""
    out = {spec.root}
    todo = [spec.root]
    while todo:
        m = spec.modules.get(todo.pop())
        if m is None:
            continue
        for e in m.extends:
            if e in spec.modules and e not in out:
                out.add(e)
                todo.append(e)
    return out


def variable_summaries(spec: SpecIR) -> dict[str, VariableSummary]:
    """Per state variable of the root module (and modules it EXTENDS): type (from the type invariant), initial value, who changes / checks it.

    * ``type_prose`` comes from a conjunct ``x \\in S`` (or ``x \\subseteq S``) of a
      definition with role ``type_invariant``.
    * ``initial`` from a conjunct ``x = e`` / ``x \\in S`` of the initial predicate.
    * ``modified_by``: actions (role ``action``) that may change it (transitively).
    * ``constrained_by``: invariants (role ``invariant``, excluding type
      invariants) that read it, transitively through the definitions they use.
    """
    ctx = _ctx_or_none(spec)
    out: dict[str, VariableSummary] = {}
    if ctx is None:
        return out
    an = ctx.analyzer
    tr = Translator(ctx)
    variables = []
    visible = _visible_modules(spec)
    for m in spec.modules.values():
        if m.name not in visible:
            continue
        for v in m.variables:
            if v.name not in out:
                out[v.name] = VariableSummary(name=v.name, doc=v.doc)
                variables.append(v.name)
    defs = sorted(ctx.defs.items())
    for uid, d in defs:
        if ir.ROLE_TYPE_INVARIANT not in d.roles:
            continue
        body = an.tree.body(uid)
        if body is None:
            continue
        for c in _action_conjuncts(an, body, []):
            nm = an.appl_builtin(c)
            ops = operands(c) if c.tag == "OpApplNode" else []
            if nm not in ("\\in", "\\subseteq") or len(ops) != 2:
                continue
            v = an.var_of(ops[0], ROOT_ENV)
            if v is None or v not in out or out[v].type_prose is not None:
                continue
            if nm == "\\in":
                t = _type_phrase(tr, ops[1])
                tag = type_tag(tr, ops[1])
            else:
                p = tr.ph(ops[1])
                t = Ph(f"a set of {tr.wrap(p, (ATOM, PHRASE))}", PHRASE, p.fallback)
                inner = type_tag(tr, ops[1])
                tag = f"Set<{inner}>" if inner else None
            out[v].type_tag = tag
            # the tag helps for containers; for scalars it would only repeat the phrase
            text = t.text + (f" ({tag})" if tag and tag.startswith(("Map<", "Set<", "List<", "{")) else "")
            out[v].type_prose = Prose(text, [], tr.tla(c), loc_of(c), t.fallback)
    for src, env in ctx.init_sources:
        for c in _action_conjuncts(an, src, []):
            ref = operator_ref(c) if c.tag == "OpApplNode" else None
            if ref is not None and ref.tag == "UserDefinedOpKindRef" and not an.is_std(ref_uid(ref)) \
                    and not operands(c):
                b = an.tree.body(ref_uid(ref))
                cs = _action_conjuncts(an, b, []) if b is not None else []
            else:
                cs = [c]
            for c2 in cs:
                nm = an.appl_builtin(c2)
                ops = operands(c2) if c2.tag == "OpApplNode" else []
                if nm not in ("=", "\\in") or len(ops) != 2:
                    continue
                v = an.var_of(ops[0], ROOT_ENV)
                if v is None or v not in out or out[v].initial is not None:
                    continue
                rhs = ops[1]
                gs = bound_groups(rhs) if an.appl_builtin(rhs) == "$FcnConstructor" else []
                if nm == "=" and len(gs) == 1 and len(gs[0].symbols) == 1 and gs[0].domain is not None \
                        and not gs[0].tuple and len(operands(rhs)) == 1:
                    # [x \in S |-> e]  ->  "starts as e for every `x` in S"
                    val = tr.ph(operands(rhs)[0])
                    dom = tr.ph(gs[0].domain)
                    x = _code(an.tree.name(gs[0].symbols[0]) or "?")
                    p = Ph("", ATOM, val.fallback or dom.fallback)
                    text = (f"starts as {tr.wrap(val, (ATOM, PHRASE, ARITH, INFIX))} for every {x} in "
                            f"{tr.wrap(dom, (ATOM, PHRASE))}")
                else:
                    p = tr.ph(rhs)
                    text = f"starts as {tr.wrap(p, (ATOM, PHRASE, ARITH, INFIX, OPEN))}" if nm == "=" else \
                        f"starts as any value in {tr.wrap(p, (ATOM, PHRASE, OPEN))}"
                out[v].initial = Prose(text, [], tr.tla(c2), loc_of(c2), p.fallback)
    for _uid, d in defs:
        if ir.ROLE_ACTION in d.roles:
            for v in d.vars_primed:
                if v in out:
                    out[v].modified_by.append(d.name)
        if ir.ROLE_INVARIANT in d.roles and ir.ROLE_TYPE_INVARIANT not in d.roles:
            for v in d.vars_read:
                if v in out:
                    out[v].constrained_by.append(d.name)
    for s in out.values():
        s.modified_by = sorted(set(s.modified_by))
        s.constrained_by = sorted(set(s.constrained_by))
    return out


# -- model scope ----------------------------------------------------------------


def _set_items(value: str) -> list[str] | None:
    v = value.strip()
    if not (v.startswith("{") and v.endswith("}")):
        return None
    inner = v[1:-1].strip()
    if not inner:
        return []
    if "{" in inner or "<<" in inner:
        return None
    return [x.strip() for x in inner.split(",")]


def _noun(name: str, count: int) -> str:
    """'Groups' -> 'groups' / 'group' (only for names ending in s); else 'values'."""
    if re.fullmatch(r"[A-Z][a-z]+s", name):
        base = name.lower()
        return base if count != 1 else base[:-1]
    return "values" if count != 1 else "value"


def model_scope(spec: SpecIR) -> list[Prose]:
    """What the model is checked with, in plain words (one Prose per constant)."""
    m = spec.model
    if m is None:
        return []
    mvs = set(m.model_values)
    names = list(m.constants) + [c for c in m.overrides if c not in m.constants]  # cfg order
    members: dict[str, list[str]] = {}
    for c, v in m.constants.items():
        for item in _set_items(v) or []:
            members.setdefault(item, []).append(c)
    out: list[Prose] = []
    for c in names:
        cm = "{{const:%s}}" % c
        if c in m.overrides:
            rep = m.overrides[c]
            target = rep.split()[-1]
            out.append(Prose(f"{cm} is replaced by {{{{def:{target}}}}}", [], f"{c} <- {rep}"))
            continue
        val = m.constants[c]
        tla = f"{c} = {val}"
        items = _set_items(val)
        if items is not None:
            n = len(items)
            if n == 0:
                out.append(Prose(f"{cm} = `{{}}`: the empty set", [], tla))
                continue
            if all(i in mvs for i in items):
                kind = " - symbolic values" if n != 1 else " - a symbolic value"
            else:
                kind = ""
            out.append(Prose(f"{cm} = `{val}`: {n} {_noun(c, n)} ({', '.join(items)}){kind}", [], tla))
        elif val in mvs:
            owners = members.get(val, [])
            if owners:
                ref = _join_list(["{{const:%s}}" % o for o in owners])
                out.append(Prose(f"{cm} = `{val}`: the symbolic value `{val}`, an element of {ref}", [], tla))
            else:
                out.append(Prose(f"{cm} = `{val}`: a symbolic value, different from every other value", [], tla))
        else:
            out.append(Prose(f"{cm} = `{val}`", [], tla))
    return out


# -- fairness & trust checklist ----------------------------------------------------------


def _checked_spec_uid(ctx: AnalysisContext, spec: SpecIR) -> int | None:
    if spec.model is not None and spec.model.specification:
        return ctx.uid_of(spec.model.specification)
    for uid, d in sorted(ctx.defs.items()):
        if ir.ROLE_SPEC in d.roles and d.name == "Spec":
            return uid
    for uid, d in sorted(ctx.defs.items()):
        if ir.ROLE_SPEC in d.roles:
            return uid
    return None


def fairness_conditions(spec: SpecIR) -> list[tuple[str, str, Prose]]:
    """``(kind, action_tla, Prose)`` for every WF_/SF_ of the checked spec (kind "weak"/"strong").

    Found in the conjuncts of the specification, through temporal definitions it
    uses (e.g. ``Fairness``) and under ``\\A`` (reported as "For every ...").
    """
    ctx = _ctx_or_none(spec)
    if ctx is None:
        return []
    uid = _checked_spec_uid(ctx, spec)
    if uid is None:
        return []
    an = ctx.analyzer
    tr = Translator(ctx)
    out: list[tuple[str, str, Prose]] = []
    seen: set[int] = set()

    def walk(e: ET.Element, binders: list[str]) -> None:
        name = an.appl_builtin(e)
        if e.tag == "LabelNode":
            b = first_child(e.find("body"))
            if b is not None:
                walk(b, binders)
            return
        if name in _CONJ:
            for x in operands(e):
                walk(x, binders)
            return
        if name in ("$BoundedForall", "$UnboundedForall") and len(operands(e)) == 1:
            bp = tr.bounds_phrase(e)
            walk(operands(e)[0], binders + ([bp[0]] if bp else [tr.tla(e)]))
            return
        if name in ("$WF", "$SF") and len(operands(e)) == 2:
            act = operands(e)[1]
            a = tr.ph(act, True)
            at = tr.wrap(a, (ATOM,))
            if name == "$WF":
                text = f"Weak fairness on {at}: if it stays possible forever, it eventually happens."
            else:
                text = (f"Strong fairness on {at}: if it keeps becoming possible (even intermittently), it "
                        "eventually happens - this is a strong assumption.")
            if binders:
                text = "For every " + " and every ".join(binders) + ": " + _lower(text)
            out.append(("weak" if name == "$WF" else "strong", tr.tla(act),
                        Prose(text, [], tr.tla(e), loc_of(e), a.fallback)))
            return
        ref = operator_ref(e) if e.tag == "OpApplNode" else None
        if ref is not None and ref.tag == "UserDefinedOpKindRef" and not operands(e):
            u = ref_uid(ref)
            if u is not None and u not in seen and not an.is_std(u) and (an.tree.level(u) or 0) == 3:
                seen.add(u)
                b = an.tree.body(u)
                if b is not None:
                    walk(b, binders)

    seen.add(uid)
    body = an.tree.body(uid)
    if body is not None:
        walk(body, [])
    return out


def fairness_assumptions(spec: SpecIR) -> list[Prose]:
    """Each fairness condition (WF_/SF_) of the checked specification, in plain words."""
    return [p for _k, _a, p in fairness_conditions(spec)]


def _liveness_properties(spec: SpecIR) -> list[str]:
    """cfg properties that require something to eventually happen (contain <> or ~>)."""
    ctx = _ctx_or_none(spec)
    if ctx is None or spec.model is None:
        return []
    from .review_static import _contains_builtin

    out = []
    for n in spec.model.properties:
        u = ctx.uid_of(n)
        if u is not None and _contains_builtin(ctx.analyzer, u, {"<>", "~>"}):
            out.append(n)
    return out


MODEL_VS_CODE = "Every result here is about the design as modeled, not about your implementation code."


def trust_questions_static(spec: SpecIR) -> list:
    """Trust-checklist questions answerable without running anything.

    ``model_vs_code`` (a fixed caveat) and ``fairness`` (what the model assumes
    about progress).  :mod:`tlaviz.review` fills in the other questions.
    """
    from .review_types import TrustQuestion

    out = [TrustQuestion(
        id="model_vs_code",
        question="Does this tell me my code is correct?",
        verdict="info",
        answer=MODEL_VS_CODE,
    )]
    fair = fairness_assumptions(spec)
    props = _liveness_properties(spec)
    if fair:
        answer = ("The model assumes: " + " ".join(p.text for p in fair)
                  + " Progress properties are only as believable as these assumptions.")
        verdict = "info"
    elif props:
        answer = ("The model assumes no fairness at all: the system may simply stop taking steps, so progress "
                  "properties (" + _join_list(["{{def:%s}}" % n for n in props]) + ") are not meaningful.")
        verdict = "warning"
    else:
        answer = "The model makes no fairness assumption and checks no progress property."
        verdict = "info"
    from .refinement import refinements

    refs = refinements(spec)
    if refs:
        parts = []
        rverdict = "info"
        for r in refs:
            const = [e.abstract_name for e in r.mapping if e.kind == "variable" and not e.impl_variables]
            checks = []
            if r.checked_by_cfg:
                checks.append("checked by " + _join_list(r.checked_by_cfg))
            if r.checked_by_theorem:
                checks.append("stated by theorem " + _join_list(["`%s`" % t for t in r.checked_by_theorem]))
            via = f" (through `{r.instance_name}`)" if r.instance_name else ""
            text = f"The model claims{via} to behave like {r.abstract_module}"
            text += (" (" + "; ".join(checks) + ")") if checks else ", but nothing checks the claim"
            if const:
                text += f"; {_join_list(const)} of {r.abstract_module} never change{'s' if len(const) == 1 else ''} " \
                        "under the mapping, so the claim says nothing about them"
                rverdict = "error"
            elif not checks and rverdict != "error":
                rverdict = "warning"
            parts.append(text + ".")
        out.append(TrustQuestion(
            id="refinement",
            question="Does it really behave like the simpler spec?",
            verdict=rverdict,
            answer=" ".join(parts) + " Whether the claim holds is shown by the model-check run.",
        ))
    out.append(TrustQuestion(
        id="fairness",
        question="What does the model assume about things eventually happening?",
        verdict=verdict,
        answer=answer,
        finding_ids=["liveness-without-fairness"] if verdict == "warning" else [],
    ))
    return out
