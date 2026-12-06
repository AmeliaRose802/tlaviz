r"""Flatten the next-state relation into labelled disjuncts for precise action labels.

TLC labels a transition with the name of the definition whose body produced it,
but it stops splitting the next-state relation at conjunctions: for
``Next == Tick \\/ (ProtocolNext /\\ UNCHANGED t)`` every protocol step is
labelled ``Next``.  We therefore rewrite the relation, in a generated wrapper
module, into an equivalent disjunction ``TLAVIZ_Act_1 \\/ ... \\/ TLAVIZ_Act_n``
using only sound identities:

* ``(A \\/ B) /\\ C  ==  (A /\\ C) \\/ (B /\\ C)``  (and symmetrically; conjunct
  order is preserved, which also preserves TLC's left-to-right evaluation)
* ``\\E x \\in S : (A \\/ B)  ==  (\\E x \\in S : A) \\/ (\\E x \\in S : B)``
* ``N  ==  body(N)`` for a call of a *zero-parameter*, non-LOCAL, non-recursive
  operator defined (without a top-level LET) in the root module or a module it
  EXTENDS, called without an instance prefix.
* For such an operator *with* (first-order) parameters whose body is itself a
  disjunction/conjunction/quantifier structure, ``P(args) == \/_k P_k(args)``
  where ``P_k(params) == D_k`` are new module-level helper operators with the
  same parameter names, one per flattened disjunct ``D_k`` of P's body (same
  scope as P itself, so no variable capture is possible).

Everything else (parameterized calls whose body is a plain conjunction, such as
``ReceiveConfig(q)``, IF/CASE, LET, instance calls, ...) is a leaf.  Leaves and quantifier bounds are verbatim
source slices placed at their *original columns* (so layout-sensitive
``/\\``/``\\/`` lists parse exactly as in the source) inside parentheses.

The structure comes from :mod:`tlaviz.analyze` (SANY based).  Any doubt raises
:class:`Unsupported`; callers then fall back to TLC's own labels.
"""

from __future__ import annotations

import itertools
import re
from dataclasses import dataclass

from .ir import ActionNode, Definition, SpecIR

ACT_PREFIX = "TLAVIZ_Act_"
HELPER_PREFIX = "TLAVIZ_P_"
FLAT_NEXT = "TLAVIZ_FlatNext"
MAX_DISJUNCTS = 2000


class Unsupported(Exception):
    pass


@dataclass
class Flattened:
    defs: str  # TLA+ definitions for the wrapper module (helpers, TLAVIZ_Act_i and FLAT_NEXT)
    labels: dict[str, str]  # wrapper operator name -> display label (leaf action name)
    acts: list[str]  # TLAVIZ_Act_i names in order


Term = tuple  # (labels, parenthesized block, bindings-assignment markers)


def _same_expr(a: str, b: str) -> bool:
    """``a`` and ``b`` are the same source text up to whitespace and enclosing parentheses."""
    return _unparen(a) == _unparen(b)


def _unparen(t: str) -> str:
    t = t.strip()
    while t.startswith("(") and t.endswith(")"):
        depth = 0
        for i, ch in enumerate(t):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and i < len(t) - 1:
                return t  # the first "(" closes before the end: not enclosing
        t = t[1:-1].strip()
    return t


def _pad(text: str, col: int) -> str:
    if col < 1:
        raise Unsupported("bad column")
    return " " * (col - 1) + text


def _paren(block: str) -> str:
    return " (\n" + block + "\n )"


_MARK = "\x00ARG{}\x00"
_MARK_RE = re.compile("\x00ARG(\\d+)\x00")
_INTERNAL = 10**9  # an assignment already made inside a helper operator


def _bound_names(bounds: str) -> list[str]:
    """Identifiers bound by a quantifier's verbatim bound text, e.g.
    ``c \\in Clients, <<x, y>> \\in S, z`` -> c, x, y, z (top-level commas only)."""
    import re

    parts, depth, cur = [], 0, ""
    i = 0
    while i < len(bounds):
        ch = bounds[i]
        two = bounds[i : i + 2]
        if two in ("<<", ">>"):
            depth += 1 if two == "<<" else -1
            cur += two
            i += 2
            continue
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
        i += 1
    parts.append(cur)
    names: list[str] = []
    for part in parts:
        lhs = part.split("\\in", 1)[0]
        for n in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", lhs):
            if n not in names:
                names.append(n)
    return names


class _Flattener:
    def __init__(self, spec: SpecIR, args: bool = False):
        self.spec = spec
        self.args = args  # also record the bindings of each step in TLAVIZ_args
        closure: set[str] = {spec.root}
        todo = [spec.root]
        while todo:
            m = todo.pop()
            for src, dst, kind in spec.module_edges:
                if src == m and kind == "extends" and dst not in closure:
                    closure.add(dst)
                    todo.append(dst)
        self.defs: dict[str, list[Definition]] = {}
        for mod in spec.modules.values():
            if mod.name in closure and not mod.is_standard:
                for d in mod.definitions:
                    self.defs.setdefault(d.name, []).append(d)
        self.helpers: list[str] = []  # helper definitions, in dependency order
        self.helper_labels: dict[str, str] = {}
        self.group_labels: set[tuple[str, ...]] = set()
        self.records: list[tuple[str, int]] = []  # marker id -> (record text, number of fields)

    # ---- bindings (args mode) -------------------------------------------------
    def _record(self, ctx: tuple[str, ...], call: ActionNode | None) -> tuple[str, int]:
        fields: list[tuple[str, str]] = []
        passed: set[str] = set()
        if call is not None and call.args:
            ds = self.defs.get(call.name or "", [])
            if len(ds) == 1 and len(ds[0].params) == len(call.args) and not any(p.arity for p in ds[0].params):
                for p, a in zip(ds[0].params, call.args):
                    passed.add(a.strip())
                    if "\n" not in a and a.strip():
                        fields.append((p.name, a.strip()))
        for n in ctx:
            if n not in passed and all(f != n for f, _ in fields):
                fields.append((n, n))
        if not fields:
            return "<<>>", 0
        return "[" + ", ".join(f"{f} |-> {e}" for f, e in fields) + "]", len(fields)

    def _with_assignment(self, blk: str, ctx: tuple[str, ...], call: ActionNode | None) -> tuple[str, list]:
        if not self.args:
            return blk, []
        rec, n = self._record(ctx, call)
        self.records.append((rec, n))
        m = len(self.records) - 1
        return _paren(blk + " /\\\n " + _MARK.format(m)), [(m, n)]

    def render(self, blk: str, asg: list) -> str:
        """Replace the assignment markers: exactly one assignment stays active (the
        binding-richest one, or the one inside a helper)."""
        if not self.args:
            return blk
        internal = [a for a in asg if a[0] is None]
        if len(internal) > 1:
            raise Unsupported("two conjuncts both bind the step's arguments")
        active = None if internal else max(asg, key=lambda a: a[1])[0] if asg else None
        if not asg:
            raise Unsupported("a step without bindings record")

        def sub(mo):
            k = int(mo.group(1))
            return f"TLAVIZ_args' = {self.records[k][0]}" if k == active else "TRUE"

        return _MARK_RE.sub(sub, blk)

    # ---- structure ----------------------------------------------------------------
    def expandable_with_params(self, name: str, nargs: int) -> Definition | None:
        ds = self.defs.get(name, [])
        if len(ds) != 1:
            return None
        d = ds[0]
        if not d.params or len(d.params) != nargs or any(p.arity for p in d.params):
            return None
        if d.local or d.recursive or d.is_function or d.body_source.lstrip().startswith("LET"):
            return None
        return d

    def expandable(self, name: str) -> Definition | None:
        ds = self.defs.get(name, [])
        if len(ds) != 1:
            return None
        d = ds[0]
        if d.params or d.local or d.recursive or d.is_function:
            return None
        if d.body_source.lstrip().startswith("LET"):
            return None
        return d

    def leaf(self, node: ActionNode, labels: tuple[str, ...], ctx: tuple[str, ...] = ()) -> list:
        if node.loc is None or not node.text.strip() or node.text != node.text.strip():
            raise Unsupported("leaf without exact location")
        blk, asg = self._with_assignment(
            _paren(_pad(node.text, node.loc.col)), ctx, node if node.kind == "call" else None
        )
        return [(labels, blk, asg)]

    def flatten(self, node: ActionNode, ctx: tuple[str, ...] = ()) -> list:
        k = node.kind
        if k == "leaf":
            return self.leaf(node, (), ctx)
        if k == "call":
            name = node.name or ""
            if node.args:
                return self.param_call(node, name, ctx)
            d = None if ("!" in node.text or not node.children) else self.expandable(name)
            if d is None or len(node.children) != 1:
                return self.leaf(node, (name,) if name else (), ctx)
            if not _same_expr(node.children[0].text, d.body_source):
                raise Unsupported(f"body of {name} does not match its definition")
            inner = self.flatten(node.children[0], ctx)
            if len(inner) == 1:  # an atomic action: whatever it calls inside is a fragment of it
                return [((name,), inner[0][1], inner[0][2])]
            return self.name_alternatives(inner, name)
        if k == "or":
            if not node.children:
                raise Unsupported("empty disjunction")
            out: list = []
            for c in node.children:
                out += self.flatten(c, ctx)
            return self.check(out)
        if k == "and":
            if not node.children:
                raise Unsupported("empty conjunction")
            parts = [self.flatten(c, ctx) for c in node.children]
            total = 1
            for p in parts:
                total *= len(p)
            if total > MAX_DISJUNCTS:
                raise Unsupported("too many disjuncts")
            # Which conjuncts name the step: those that are themselves a choice
            # among alternatives, and single calls whose fellow conjuncts change no
            # variable (guards / UNCHANGED), e.g. `m.config > c /\ RequestConfig(g)`;
            # in `x = i /\ Bump(x, 1) /\ y' = y` the call is just a fragment.
            donors = []
            for i, (c, p) in enumerate(zip(node.children, parts)):
                others = [o for j, o in enumerate(node.children) if j != i]
                donors.append(len(p) > 1 or all(not o.vars_primed and not o.uncertain for o in others))
            out = []
            for combo in itertools.product(*parts):
                labels: list[str] = []
                asg: list = []
                for donor, (labs, _, a) in zip(donors, combo):
                    asg += a
                    if donor:
                        labels += [x for x in labs if x not in labels]
                if len([a for a in asg if a[0] is None]) > 1:
                    raise Unsupported("two conjuncts both bind the step's arguments")
                out.append((tuple(labels), _paren(" /\\\n".join(blk for _, blk, _ in combo)), asg))
            return out
        if k == "exists":
            bounds = node.bounds or ""
            first_line = node.text.split("\n", 1)[0]
            idx = first_line.find(bounds) if bounds else -1
            if (
                not bounds
                or node.loc is None
                or len(node.children) != 1
                or not node.text.startswith("\\E")
                or idx < 0
            ):
                raise Unsupported("unsupported quantifier")
            col = node.loc.col + idx
            inner_ctx = ctx + tuple(n for n in _bound_names(bounds) if n not in ctx)
            return [
                (labs, _paren(" \\E\n" + _pad(bounds, col) + "\n :\n" + blk), asg)
                for labs, blk, asg in self.flatten(node.children[0], inner_ctx)
            ]
        raise Unsupported(f"unknown node kind {k}")

    def param_call(self, node: ActionNode, name: str, ctx: tuple[str, ...] = ()) -> list:
        own = ((name,) if name else ())
        d = None
        if "!" not in node.text and len(node.children) == 1 and node.children[0].kind != "leaf":
            d = self.expandable_with_params(name, len(node.args))
        if d is None or any("\n" in a or not a.strip() for a in node.args):
            return self.leaf(node, own, ctx)
        if not _same_expr(node.children[0].text, d.body_source):
            raise Unsupported(f"body of {name} does not match its definition")
        pnames = [p.name for p in d.params]
        passed = {a.strip() for a in node.args}
        # bound names of the call site that are not passed as arguments travel as
        # extra helper parameters (so the step's record can still show them)
        extras = [n for n in ctx if n not in passed and n not in pnames] if self.args else []
        inner = self.flatten(node.children[0], tuple(pnames + extras))
        if len(inner) < 2:
            return self.leaf(node, own, ctx)
        params = ", ".join(pnames + extras)
        args = ", ".join([a.strip() for a in node.args] + extras)
        out: list = []
        for labs, blk, asg in self.name_alternatives(inner, name):
            helper = f"{HELPER_PREFIX}{len(self.helpers) + 1}"
            self.helpers.append(f"{helper}({params}) ==\n{self.render(blk, asg)}\n")
            self.helper_labels[helper] = " /\\ ".join(labs)
            out.append((labs, _paren(f" {helper}({args})"), [(None, _INTERNAL)] if self.args else []))
        return self.check(out)

    def name_alternatives(self, inner: list, name: str) -> list:
        """Labels for the alternatives of operator ``name``: an inner label when it
        identifies the alternative uniquely (or names an operator's own group of
        alternatives), else ``name`` itself (anonymous alternatives, or ones that
        merely call the same helper fragment)."""
        counts: dict[tuple[str, ...], int] = {}
        for labs, _, _ in inner:
            counts[labs] = counts.get(labs, 0) + 1
        own = (name,) if name else ()
        out: list = []
        for labs, blk, asg in inner:
            if labs and (counts[labs] == 1 or labs in self.group_labels):
                out.append((labs, blk, asg))
            else:
                if own and counts[labs] > 1:
                    self.group_labels.add(own)
                out.append((own, blk, asg))
        return out

    @staticmethod
    def check(terms: list) -> list:
        if len(terms) > MAX_DISJUNCTS:
            raise Unsupported("too many disjuncts")
        return terms


def flatten_next(spec: SpecIR, next_name: str | None, default_label: str, *, args: bool = False) -> Flattened:
    """Flatten ``spec.next_tree`` (the model's next-state relation).

    ``next_name`` is the cfg/derived NEXT operator name (``None`` when the
    relation is an expression inside ``[][...]_v``); it must be expandable and
    its body must be the tree's root.

    With ``args`` every disjunct also assigns ``TLAVIZ_args'`` (a variable the
    caller must declare) the record of the values bound for this step: the called
    action's parameters (named as in its definition, e.g. ``Issue(client)``) and
    the enclosing ``\\E`` bound names not passed as arguments; ``<<>>`` when none.
    This adds one variable and changes no other variable, so the steps of the
    spec's variables are exactly the same.
    """
    if spec.next_tree is None or not spec.ok:
        raise Unsupported("no next-state tree")
    fl = _Flattener(spec, args=args)
    if next_name is not None:
        d = fl.expandable(next_name)
        if d is None or not _same_expr(spec.next_tree.text, d.body_source):
            raise Unsupported("next-state operator cannot be expanded")
    terms = fl.flatten(spec.next_tree)
    if not terms:
        raise Unsupported("nothing to flatten")
    defs: list[str] = list(fl.helpers)
    labels: dict[str, str] = dict(fl.helper_labels)
    for i, (labs, blk, asg) in enumerate(terms, 1):
        name = f"{ACT_PREFIX}{i}"
        defs.append(f"{name} ==\n{fl.render(blk, asg)}\n")
        labels[name] = " /\\ ".join(labs) if labs else default_label
    defs.append(f"{FLAT_NEXT} ==\n" + "\n".join(f"  \\/ {ACT_PREFIX}{i}" for i in range(1, len(terms) + 1)) + "\n")
    return Flattened(defs="".join(defs), labels=labels, acts=[f"{ACT_PREFIX}{i}" for i in range(1, len(terms) + 1)])
