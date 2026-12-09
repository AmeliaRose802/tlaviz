"""Build the tlaviz IR (:class:`~tlaviz.ir.SpecIR`) from SANY's semantic tree.

Public API::

    analyze(path, cfg_path=None) -> SpecIR
    default_cfg(spec_path) -> str | None

Everything is derived from SANY's *resolved* semantic tree (see
:mod:`tlaviz.sany`); source text is always a verbatim slice of the file at the
locations SANY reports.  Only a few purely lexical facts are read directly from
the source text, because SANY's XML does not export them: ``EXTENDS`` lists,
``LOCAL`` markers, theorem keywords, comments (documentation) and PlusCal
algorithm blocks (which live inside comments).

Comments (documentation)
------------------------
* A comment block directly above a definition, THEOREM / LEMMA / PROPOSITION /
  COROLLARY or ASSUME / AXIOM (no blank line between) is its ``doc``; without one,
  a trailing ``\\*`` comment on its first line is used.
* Declared constants / variables: a name's own comment (a trailing ``\\*`` comment
  when it is alone on its line, else the block directly above its line) wins; the
  block above the ``CONSTANTS`` / ``VARIABLES`` keyword documents every name of that
  declaration that has no comment of its own.
* A comment block followed by a blank line is a *section heading*
  (``ModuleIR.sections``) for the definitions after it up to the next section or the
  next definition with its own comment; it is nobody's ``doc``.
* ``@tlaviz: <template>`` (step label), ``@tlaviz owner: <Name>`` (variables) and
  ``@tlaviz actor: <Name>`` (actions) lines are annotations, not documentation.

Variable-usage analysis
-----------------------
For every expression the analyzer computes an :class:`Effect`:

* ``read``      - variables referenced unprimed.  Variables that only occur
  inside ``UNCHANGED`` are *not* counted as read.
* ``primed``    - variables that may be modified: primed somewhere outside of
  ``UNCHANGED`` (``x' = x`` counts as primed - this is a syntactic fact), plus
  variables of an ``UNCHANGED`` that sits under a context that does not assert
  it (negation, implication, ``\\A``, IF conditions, temporal operators ...).
* ``unchanged`` - variables asserted ``UNCHANGED`` on *every* path:
  conjunctions take the union, disjunctions / IF / CASE branches the
  intersection.
* ``uncertain`` - the sets may be incomplete: priming/UNCHANGED of an operator
  parameter whose argument is unknown (analysing ``GroupStep(A) == A /\\ ...``
  on its own), application of an unknown higher-order parameter, a parameter
  used directly as a formula, recursion through an action-level operator.

The analysis is transitive: user-defined operators are expanded with their
actual arguments (``Foo(x)`` where ``Foo(a) == a' = 1`` primes ``x``),
``vars'`` / ``UNCHANGED vars`` expand ``vars``, ``INSTANCE`` substitutions are
followed (``C!Inc`` with ``count <- c`` primes ``c``) and ``LAMBDA`` /
operator arguments are resolved.  Operators of standard modules (Naturals,
Sequences, TLC, ...) are treated as opaque functions of their arguments.

Roles
-----
``init``/``next``/``spec``/``invariant``/``property``/``constraint``/
``action_constraint`` come from the cfg (and the decomposition of the
SPECIFICATION formula ``Init /\\ [][Next]_vars /\\ Fairness``, which also yields
``vars_tuple`` and ``fairness``).  Without a cfg, the conventional names
``Spec`` (temporal level), ``Init`` (state level) and ``Next`` (action level)
are used when they exist.  ``type_invariant`` is purely name based: a state- or
constant-level definition named ``TypeOK``, ``TypeInvariant`` or ``TypeInv``
(that is an invariant of the cfg, or any such definition when the cfg lists no
invariants).  ``action`` marks every operator called in the Next tree whose body
is a real action, ``action_group`` those whose body is a pure choice (``\\/``,
``\\E``) among other actions (e.g. PlusCal's ``proc(self)``),
``action_fragment`` action-level operators only used *inside* actions (e.g. a
conjunct within an IF), and ``helper`` everything without another role.
Independently of the cfg, every temporal definition of the shape
``Init /\\ [][Next]_v /\\ ...`` (a state-level conjunct plus ``[][A]_v``,
possibly through other temporal definitions) gets ``spec`` and one built from ``WF_``/``SF_``
(without ``[][..]_v``) gets ``fairness``.

``x' = x`` (the same variable on both sides) is treated exactly like
``UNCHANGED x``.
"""

from __future__ import annotations

import os
import re
import textwrap
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path

from . import ir
from .cfg import read_cfg
from .ir import (
    ActionNode,
    Assumption,
    Constant,
    Definition,
    Diagnostic,
    Instance,
    Level,
    Loc,
    ModelConfig,
    ModuleIR,
    Param,
    PlusCalInfo,
    SpecIR,
    StateMachine,
    Theorem,
    Transition,
    Variable,
)
from .sany import (
    CONSTANT_KIND,
    VARIABLE_KIND,
    SanyTree,
    SourceFile,
    bound_groups,
    first_child,
    level_of,
    loc_of,
    operands,
    operator_ref,
    ref_uid,
    run_sany,
)

TYPE_INVARIANT_NAMES = ("TypeOK", "TypeInvariant", "TypeInv")

MAX_CALL_DEPTH = 24  # Next-tree expansion depth (nested user operator calls)
MAX_TREE_NODES = 5000  # safety bound on the size of the Next tree
MAX_PATTERN_DEPTH = 16  # state-machine pattern search through operator calls

NORMAL, PRIMED, UNCH = 0, 1, 2

_CONJ = {"\\land", "$ConjList"}
_DISJ = {"\\lor", "$DisjList"}
_EXISTS = {"$BoundedExists", "$UnboundedExists"}
_BOOL_CONNECTIVES = {"\\lnot", "=>", "\\equiv"}
_TEMPORAL = {"[]", "<>", "~>", "-+->", "$TemporalExists", "$TemporalForall"}


def default_cfg(spec_path: str) -> str | None:
    """``<Name>.cfg`` next to ``<Name>.tla`` when it exists."""
    p = Path(spec_path)
    cand = p.with_suffix(".cfg")
    return str(cand) if cand.is_file() else None


# ==========================================================================
# Effects
# ==========================================================================

_EMPTY_SET: frozenset[str] = frozenset()


@dataclass(frozen=True)
class Effect:
    read: frozenset[str] = _EMPTY_SET
    primed: frozenset[str] = _EMPTY_SET
    unchanged: frozenset[str] = _EMPTY_SET
    uncertain: bool = False
    opaque: bool = False  # depends on an unresolved operator parameter

    def mentioned(self) -> frozenset[str]:
        return self.read | self.primed | self.unchanged

    def flag(self, uncertain: bool = False, opaque: bool = False) -> Effect:
        if (uncertain and not self.uncertain) or (opaque and not self.opaque):
            return Effect(self.read, self.primed, self.unchanged, self.uncertain or uncertain, self.opaque or opaque)
        return self


EMPTY = Effect()


def _union(effs: list[Effect]) -> Effect:
    if not effs:
        return EMPTY
    if len(effs) == 1:
        return effs[0]
    r: set[str] = set()
    p: set[str] = set()
    u: set[str] = set()
    unc = opq = False
    for e in effs:
        r |= e.read
        p |= e.primed
        u |= e.unchanged
        unc = unc or e.uncertain
        opq = opq or e.opaque
    return Effect(frozenset(r), frozenset(p), frozenset(u), unc, opq)


def _disj(effs: list[Effect]) -> Effect:
    if not effs:
        return EMPTY
    base = _union(effs)
    common = effs[0].unchanged
    for e in effs[1:]:
        common = common & e.unchanged
    return Effect(base.read, base.primed, common, base.uncertain, base.opaque)


def _generic(effs: list[Effect]) -> Effect:
    """Combination under a context that does not assert its operands' UNCHANGED."""
    base = _union(effs)
    if not base.unchanged:
        return base
    return Effect(base.read, base.primed | base.unchanged, _EMPTY_SET, base.uncertain, base.opaque)


def _in_mode(eff: Effect, mode: int) -> Effect:
    """Effect of an expression evaluated under ``'`` (PRIMED) or ``UNCHANGED`` (UNCH)."""
    if mode == NORMAL:
        return eff
    vs = eff.mentioned()
    unc = eff.uncertain or eff.opaque
    if mode == PRIMED:
        return Effect(_EMPTY_SET, vs, _EMPTY_SET, unc, eff.opaque)
    return Effect(_EMPTY_SET, _EMPTY_SET, vs, unc, eff.opaque)


# ==========================================================================
# Environments
# ==========================================================================


class _Sentinel:
    def __init__(self, name: str):
        self.name = name

    def __repr__(self) -> str:  # pragma: no cover - debugging aid
        return self.name


BOUND = _Sentinel("BOUND")  # bound variable of a quantifier / constructor: a plain value
UNKNOWN = _Sentinel("UNKNOWN")  # operator parameter whose argument is unknown


class ArgBinding:
    """An operator parameter (or INSTANCE substitution) bound to an argument expression."""

    __slots__ = ("elem", "env", "_cache")

    def __init__(self, elem: ET.Element, env: Env):
        self.elem = elem
        self.env = env
        self._cache: dict[bool, Effect] = {}

    def effect(self, an: Analyzer, formula: bool) -> Effect:
        e = self._cache.get(formula)
        if e is None:
            e = an.eff(self.elem, self.env, NORMAL, formula)
            self._cache[formula] = e
        return e


class OpBinding:
    """A higher-order parameter bound to an operator argument (``OpArgNode``)."""

    __slots__ = ("ref", "env")

    def __init__(self, ref: ET.Element, env: Env):
        self.ref = ref
        self.env = env


class Env:
    __slots__ = ("parent", "vars", "has_subst")

    def __init__(self, parent: Env | None = None, bindings: dict | None = None, subst: bool = False):
        self.parent = parent
        self.vars = bindings or {}
        self.has_subst = subst or (parent.has_subst if parent is not None else False)

    def lookup(self, uid: int | None):
        env: Env | None = self
        while env is not None:
            if uid in env.vars:
                return env.vars[uid]
            env = env.parent
        return None

    def extend(self, bindings: dict, subst: bool = False) -> Env:
        if not bindings and not subst:
            return self
        return Env(self, bindings, subst)


ROOT_ENV = Env()


# ==========================================================================
# Comments (documentation) - lexical
# ==========================================================================


@dataclass
class _Comment:
    kind: str  # "line" | "block"
    start_line: int
    start_idx: int
    end_line: int
    end_idx: int  # exclusive index on end_line
    body: str  # text without the comment delimiters


class CommentIndex:
    """Comment spans and per-line classification of a source file."""

    def __init__(self, src: SourceFile):
        self.src = src
        self.comments: list[_Comment] = []
        nlines = len(src.lines)
        self.has_code = [False] * (nlines + 2)
        self.has_comment = [False] * (nlines + 2)
        self._scan()

    def _scan(self) -> None:
        lines = self.src.lines
        ln, i = 1, 0
        nlines = len(lines)

        def mark_comment(l1: int, l2: int) -> None:
            for x in range(l1, l2 + 1):
                self.has_comment[x] = True

        while ln <= nlines:
            line = lines[ln - 1]
            if i >= len(line):
                ln += 1
                i = 0
                continue
            c = line[i]
            if c.isspace():
                i += 1
                continue
            if line.startswith("\\*", i):
                self.comments.append(_Comment("line", ln, i, ln, len(line), line[i + 2 :]))
                mark_comment(ln, ln)
                ln += 1
                i = 0
                continue
            if line.startswith("(*", i):
                depth = 0
                sl, si = ln, i
                parts: list[str] = []
                cur_start = i + 2
                j = i
                l2 = ln
                done = False
                while l2 <= nlines and not done:
                    text = lines[l2 - 1]
                    while j < len(text):
                        if text.startswith("(*", j):
                            depth += 1
                            j += 2
                        elif text.startswith("*)", j):
                            depth -= 1
                            j += 2
                            if depth == 0:
                                parts.append(text[cur_start : j - 2])
                                done = True
                                break
                        else:
                            j += 1
                    if not done:
                        parts.append(text[cur_start:])
                        l2 += 1
                        j = 0
                        cur_start = 0
                if not done:  # unterminated: until EOF
                    l2 = nlines
                    j = len(lines[-1]) if lines else 0
                self.comments.append(_Comment("block", sl, si, l2, j, "\n".join(parts)))
                mark_comment(sl, l2)
                ln, i = l2, j
                continue
            if c == '"':
                self.has_code[ln] = True
                j = i + 1
                while j < len(line) and line[j] != '"':
                    j += 2 if line[j] == "\\" else 1
                i = j + 1
                continue
            self.has_code[ln] = True
            i += 1

    def line_kind(self, ln: int) -> str:
        if ln < 1 or ln > len(self.src.lines):
            return "none"
        if self.has_code[ln]:
            return "code"
        if self.has_comment[ln]:
            return "comment"
        return "blank"

    def comments_in(self, l1: int, l2: int) -> list[_Comment]:
        return [c for c in self.comments if l1 <= c.start_line <= l2]

    def preceding_block(self, line: int) -> list[_Comment]:
        """Comments on the comment-only lines directly above ``line`` (no blank line)."""
        j = line - 1
        while j >= 1 and self.line_kind(j) == "comment":
            j -= 1
        first = j + 1
        if first >= line:
            return []
        cs = [c for c in self.comments if first <= c.start_line < line and c.end_line < line]
        # Drop PlusCal algorithm / translation markers and everything before them.
        keep: list[_Comment] = []
        for c in cs:
            if _is_marker_comment(c):
                keep = []
            else:
                keep.append(c)
        return keep

    def trailing_line_comment(self, line: int, after_idx: int) -> _Comment | None:
        for c in self.comments:
            if c.kind == "line" and c.start_line == line and c.start_idx >= after_idx:
                if _is_marker_comment(c):
                    return None
                return c
        return None

    def code_text(self, ln: int) -> str:
        """Line text with comments and strings blanked out."""
        line = self.src.line(ln)
        chars = list(line)
        for c in self.comments:
            if c.start_line <= ln <= c.end_line:
                a = c.start_idx if c.start_line == ln else 0
                b = c.end_idx if c.end_line == ln else len(line)
                for k in range(a, min(b, len(chars))):
                    chars[k] = " "
        return "".join(chars)


_MARKER_RE = re.compile(r"--(?:fair\s+)?algorithm\b|\bBEGIN\s+TRANSLATION\b|\bEND\s+TRANSLATION\b|\bBEGIN\s+PLUSCAL\b")


def _is_marker_comment(c: _Comment) -> bool:
    return bool(_MARKER_RE.search(c.body))


def _clean_comment_lines(c: _Comment) -> list[str]:
    out = []
    for raw in c.body.split("\n"):
        s = raw.rstrip()
        if c.kind == "block":
            # Box-drawing styles: "(*****)" separators and leading " * " gutters.
            if s.strip() and set(s.strip()) <= {"*"}:
                out.append("")
                continue
            m = re.match(r"^(\s*)\*(\s|$)", s)
            if m and c.start_line != c.end_line:
                s = m.group(1) + " " + s[m.end():] if m.group(2) else ""
            s = s.rstrip("*").rstrip() if s.rstrip().endswith("*") and set(s.strip()) != {"*"} else s
        else:
            if s.strip() and set(s.strip()) <= {"*", "-", "="}:
                out.append("")
                continue
        out.append(s)
    return out


_TLAVIZ_LABEL_RE = re.compile(r"^\s*@tlaviz:\s*(.*?)\s*$")


def label_template_of(comments: list[_Comment]) -> str | None:
    """Template of the first ``@tlaviz: <template>`` line in the comments (None if absent/empty)."""
    for c in comments:
        for ln in _clean_comment_lines(c):
            m = _TLAVIZ_LABEL_RE.match(ln)
            if m and m.group(1):
                return m.group(1)
    return None


_TLAVIZ_ANN_RE = re.compile(r"^\s*@tlaviz\s+(owner|actor)\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*$")


def annotation_of(comments: list[_Comment], key: str) -> str | None:
    """Value of the first ``@tlaviz <key>: <Name>`` line (``key`` is "owner" or "actor")."""
    for c in comments:
        for ln in _clean_comment_lines(c):
            m = _TLAVIZ_ANN_RE.match(ln)
            if m and m.group(1) == key:
                return m.group(2)
    return None


def comment_text(comments: list[_Comment]) -> str | None:
    lines: list[str] = []
    for c in comments:
        lines.extend(_clean_comment_lines(c))
    # Tool annotations (e.g. Apalache's "@type: Set(Str);") are not documentation.
    lines = [ln for ln in lines if not re.match(r"\s*@(type:|tlaviz\b)", ln)]
    text = textwrap.dedent("\n".join(lines))
    # Collapse runs of blank lines; strip outer blank lines.
    out: list[str] = []
    for ln in text.split("\n"):
        ln = ln.rstrip()
        if ln == "" and (not out or out[-1] == ""):
            continue
        out.append(ln)
    while out and out[-1] == "":
        out.pop()
    res = "\n".join(out).strip("\n")
    return res or None


# ==========================================================================
# Analyzer
# ==========================================================================


@dataclass
class _Unit:
    """A leaf action of the Next tree used for state-machine detection."""

    name: str
    sources: list[tuple[ET.Element, Env]] = field(default_factory=list)


SELF = "\x00SELF"  # update target meaning "unchanged"


class Analyzer:
    def __init__(self, tree: SanyTree, spec_path: str, files: dict[str, SourceFile], std: set[str]):
        self.tree = tree
        self.spec_path = spec_path
        self.files = files  # user module name -> SourceFile
        self.std_modules = std
        self.memo: dict = {}
        self.stack: list[int] = []
        self.cuts = 0
        self.module_level_ops: set[int] = set()
        for mod in tree.modules:
            for tag, uid, _ in tree.module_members(mod):
                if tag == "UserDefinedOpKindRef" and uid is not None:
                    self.module_level_ops.add(uid)
        self.instance_locs: dict[Loc, str] = {}
        for mod in tree.modules:
            for tag, _uid, elem in tree.module_members(mod):
                if tag == "InstanceNode":
                    iloc = loc_of(elem)
                    if iloc is not None:
                        self.instance_locs[iloc] = (elem.findtext("module") or "").strip()
        self._std_cache: dict[int, bool] = {}
        self._builtin_names: dict[int, str] = {}
        self.model_value_constants: set[str] = set()
        # Applying an unknown operator parameter is uncertain only while analysing an
        # action-level definition on its own (see definition_effect).
        self.strict_params = True

    # ------------------------------------------------------------------
    # small helpers
    # ------------------------------------------------------------------
    def builtin_name(self, ref: ET.Element) -> str | None:
        if ref.tag != "BuiltInKindRef":
            return None
        uid = ref_uid(ref)
        if uid is None:
            return None
        n = self._builtin_names.get(uid)
        if n is None:
            n = self.tree.name(uid) or ""
            self._builtin_names[uid] = n
        return n

    def appl_builtin(self, e: ET.Element) -> str | None:
        if e.tag != "OpApplNode":
            return None
        ref = operator_ref(e)
        return self.builtin_name(ref) if ref is not None else None

    def is_std(self, uid: int | None) -> bool:
        if uid is None:
            return True
        r = self._std_cache.get(uid)
        if r is not None:
            return r
        node = self.tree.node(uid)
        r = True
        inst = self.instanced_from(uid)
        if inst is not None:
            r = inst in self.std_modules
        elif node is not None:
            loc = loc_of(node)
            if loc is not None and loc.file not in self.std_modules:
                r = False
                body = first_child(node.find("body"))
                if body is not None and body.tag == "SubstInNode":
                    to = body.find("instTo/ModuleNodeRef")
                    if to is not None and self.tree.name(ref_uid(to)) in self.std_modules:
                        r = True
        self._std_cache[uid] = r
        return r

    def instanced_from(self, uid: int | None) -> str | None:
        """Module name if ``uid`` is a definition imported by an INSTANCE statement.

        SANY gives such definitions (``C!Op`` or, for an unnamed ``INSTANCE M``,
        plain ``Op``) the location of the INSTANCE statement itself.
        """
        loc = self.tree.loc(uid)
        return self.instance_locs.get(loc) if loc is not None else None

    def text(self, loc: Loc | None) -> str:
        if loc is None:
            return ""
        src = self.files.get(loc.file)
        if src is None:
            return ""
        return src.slice_loc(loc)

    def elem_text(self, e: ET.Element) -> str:
        return self.text(loc_of(e))

    # ------------------------------------------------------------------
    # Effects
    # ------------------------------------------------------------------
    def eff(self, e: ET.Element | None, env: Env, mode: int, formula: bool) -> Effect:
        if e is None:
            return EMPTY
        tag = e.tag
        if tag == "OpApplNode":
            return self._eff_appl(e, env, mode, formula)
        if tag == "LetInNode":
            return self.eff(first_child(e.find("body")), env, mode, formula)
        if tag in ("SubstInNode", "APSubstInNode"):
            return self.eff(first_child(e.find("body")), self.subst_env(e, env), mode, formula)
        if tag == "LabelNode":
            return self.eff(first_child(e.find("body")), env, mode, formula)
        if tag == "OpArgNode":
            return self._eff_oparg(e, env, mode)
        return EMPTY  # numerals, strings, decimals, @, theorem/assume refs

    def subst_env(self, e: ET.Element, env: Env) -> Env:
        binds: dict = {}
        substs = e.find("substs")
        if substs is not None:
            for s in substs.findall("Subst"):
                decl = s.find("OpDeclNodeRef")
                uid = ref_uid(decl) if decl is not None else None
                val = None
                for ch in s:
                    if ch.tag != "OpDeclNodeRef":
                        val = ch
                if uid is None or val is None:
                    continue
                if val.tag == "OpArgNode":
                    arg = first_child(val.find("argument"))
                    if arg is not None:
                        binds[uid] = OpBinding(arg, env)
                else:
                    binds[uid] = ArgBinding(val, env)
        return env.extend(binds, subst=True)

    def _var_effect(self, name: str, mode: int) -> Effect:
        s = frozenset((name,))
        if mode == NORMAL:
            return Effect(read=s)
        if mode == PRIMED:
            return Effect(primed=s)
        return Effect(unchanged=s)

    def _operands_generic(self, args: list[ET.Element], env: Env, mode: int, formula: bool = False) -> Effect:
        effs = [self.eff(a, env, mode, formula) for a in args]
        return _generic(effs) if mode == NORMAL else _union(effs)

    def _eff_appl(self, e: ET.Element, env: Env, mode: int, formula: bool) -> Effect:
        ref = operator_ref(e)
        args = operands(e)
        if ref is None:
            return self._operands_generic(args, env, mode)
        rtag = ref.tag
        uid = ref_uid(ref)
        if rtag == "BuiltInKindRef":
            return self._eff_builtin(self.builtin_name(ref) or "", e, args, env, mode, formula)
        if rtag == "OpDeclNodeRef":
            b = env.lookup(uid)
            if b is not None:
                return self._apply_binding(b, args, env, mode, formula)
            if self.tree.decl_kind(uid) == VARIABLE_KIND:
                return self._var_effect(self.tree.name(uid) or "?", mode)
            return self._operands_generic(args, env, mode)
        if rtag == "FormalParamNodeRef":
            b = env.lookup(uid)
            if b is BOUND:
                return self._operands_generic(args, env, mode)
            if b is None or b is UNKNOWN:
                inner = self._operands_generic(args, env, mode)
                uncertain = mode != NORMAL or formula or (bool(args) and self.strict_params)
                return inner.flag(uncertain=uncertain, opaque=True)
            return self._apply_binding(b, args, env, mode, formula)
        if rtag == "UserDefinedOpKindRef":
            if self.is_std(uid):
                return self._operands_generic(args, env, mode)
            return self.call(uid, args, env, mode, formula)  # type: ignore[arg-type]
        return self._operands_generic(args, env, mode)

    def _apply_binding(self, b, args: list[ET.Element], env: Env, mode: int, formula: bool) -> Effect:
        if isinstance(b, ArgBinding):
            if args:  # should not happen for arity-0 bindings
                base = _in_mode(b.effect(self, False), mode) if mode != NORMAL else b.effect(self, formula)
                return _union([base, self._operands_generic(args, env, mode)])
            if mode == NORMAL:
                return b.effect(self, formula)
            return _in_mode(b.effect(self, False), mode)
        if isinstance(b, OpBinding):
            return self._apply_opref(b.ref, b.env, args, env, mode, formula)
        return self._operands_generic(args, env, mode)

    def _apply_opref(self, ref: ET.Element, def_env: Env, args: list[ET.Element], env: Env, mode: int, formula: bool,
                     depth: int = 0) -> Effect:
        """Apply an operator given as a reference (from an OpArgNode) to ``args``."""
        uid = ref_uid(ref)
        if depth > 32:
            return self._operands_generic(args, env, mode).flag(uncertain=True, opaque=True)
        if ref.tag == "UserDefinedOpKindRef":
            if self.is_std(uid):
                return self._operands_generic(args, env, mode)
            return self.call(uid, args, env, mode, formula, body_env=def_env)  # type: ignore[arg-type]
        if ref.tag in ("FormalParamNodeRef", "OpDeclNodeRef"):
            b = def_env.lookup(uid)
            if isinstance(b, OpBinding):
                return self._apply_opref(b.ref, b.env, args, env, mode, formula, depth + 1)
            if isinstance(b, ArgBinding):
                return self._apply_binding(b, args, env, mode, formula)
            if b is None and ref.tag == "OpDeclNodeRef":
                return self._operands_generic(args, env, mode)  # operator constant
            return self._operands_generic(args, env, mode).flag(uncertain=True, opaque=True)
        return self._operands_generic(args, env, mode)

    def _eff_oparg(self, e: ET.Element, env: Env, mode: int) -> Effect:
        """An operator passed as an argument to an opaque (standard/builtin) operator."""
        ref = first_child(e.find("argument"))
        if ref is None:
            return EMPTY
        uid = ref_uid(ref)
        if ref.tag == "UserDefinedOpKindRef":
            if self.is_std(uid) or uid in self.stack:
                return EMPTY
            params = self.tree.params(uid)
            env2 = env.extend({p: BOUND for p in params})
            self.stack.append(uid)  # type: ignore[arg-type]
            try:
                r = self.eff(self.tree.body(uid), env2, mode, False)
            finally:
                self.stack.pop()
            r = _generic([r]) if mode == NORMAL else r
            if (self.tree.level(uid) or 0) >= 2:
                r = r.flag(uncertain=True)
            return r
        if ref.tag in ("FormalParamNodeRef", "OpDeclNodeRef"):
            b = env.lookup(uid)
            if isinstance(b, OpBinding):
                fake = ET.Element("OpArgNode")
                arg = ET.SubElement(fake, "argument")
                arg.append(b.ref)
                return self._eff_oparg(fake, b.env, mode)
            if b is None and ref.tag == "OpDeclNodeRef":
                return EMPTY
            if b is BOUND:
                return EMPTY
            return Effect(uncertain=True, opaque=True)
        return EMPTY

    def call(self, uid: int, args: list[ET.Element], env: Env, mode: int, formula: bool,
             body_env: Env | None = None) -> Effect:
        tree = self.tree
        if uid in self.stack:
            # Recursion: the enclosing evaluation already covers the body.
            self.cuts += 1
            r = self._operands_generic(args, env, mode)
            if (tree.level(uid) or 0) >= 2:
                r = r.flag(uncertain=True)
            return r
        params = tree.params(uid)
        binds: dict = {}
        key_parts: list = []
        memo_ok = uid in self.module_level_ops
        for p, a in zip(params, args):
            if a.tag == "OpArgNode":
                ref = first_child(a.find("argument"))
                if ref is None:
                    binds[p] = UNKNOWN
                    key_parts.append(None)
                    continue
                ob = OpBinding(ref, env)
                binds[p] = ob
                ruid = ref_uid(ref)
                if ref.tag == "UserDefinedOpKindRef" and ruid in self.module_level_ops and not env.has_subst:
                    key_parts.append(("op", ruid))
                else:
                    memo_ok = False
            else:
                ab = ArgBinding(a, env)
                binds[p] = ab
                if memo_ok:
                    key_parts.append((ab.effect(self, True), ab.effect(self, False)))
        for p in params[len(args):]:
            binds[p] = UNKNOWN
            key_parts.append(None)
        base = body_env if body_env is not None else env
        if base.has_subst:
            memo_ok = False
        key = (uid, mode, formula, self.strict_params, tuple(key_parts)) if memo_ok else None
        if key is not None:
            hit = self.memo.get(key)
            if hit is not None:
                return hit
        new_env = base.extend(binds)
        cuts_before = self.cuts
        self.stack.append(uid)
        try:
            r = self.eff(tree.body(uid), new_env, mode, formula)
        finally:
            self.stack.pop()
        if key is not None and self.cuts == cuts_before:
            self.memo[key] = r
        return r

    def _eff_builtin(self, name: str, e: ET.Element, args: list[ET.Element], env: Env, mode: int,
                     formula: bool) -> Effect:
        groups = bound_groups(e)
        if groups:
            env = env.extend({s: BOUND for g in groups for s in g.symbols})
        if name == "'":
            return _union([self.eff(a, env, PRIMED if mode == NORMAL else mode, False) for a in args])
        if name == "UNCHANGED":
            return _union([self.eff(a, env, UNCH if mode == NORMAL else mode, False) for a in args])
        domains = [g.domain for g in groups if g.domain is not None]
        if mode != NORMAL:
            effs = [self.eff(a, env, mode, False) for a in args + domains]
            return _union(effs)
        if name == "=" and len(args) == 2:
            # ``x' = x`` (same variable) asserts exactly what ``UNCHANGED x`` asserts.
            for lhs, rhs in ((args[0], args[1]), (args[1], args[0])):
                lhs_r, lenv = self.resolve(lhs, env)
                if self.appl_builtin(lhs_r) == "'":
                    inner = operands(lhs_r)
                    if len(inner) == 1:
                        v = self.var_of(inner[0], lenv)
                        if v is not None and self.var_of(rhs, env) == v:
                            return Effect(unchanged=frozenset((v,)))
        if name in _CONJ:
            return _union([self.eff(a, env, NORMAL, formula) for a in args])
        if name in _DISJ:
            return _disj([self.eff(a, env, NORMAL, formula) for a in args])
        if name == "$IfThenElse" and len(args) == 3:
            cond = _generic([self.eff(args[0], env, NORMAL, True)])
            return _union([cond, _disj([self.eff(args[1], env, NORMAL, formula), self.eff(args[2], env, NORMAL, formula)])])
        if name == "$Case":
            guards: list[Effect] = []
            arms: list[Effect] = []
            for pair in args:
                ps = operands(pair) if pair.tag == "OpApplNode" else []
                if len(ps) == 2:
                    guards.append(self.eff(ps[0], env, NORMAL, True))
                    arms.append(self.eff(ps[1], env, NORMAL, formula))
                else:
                    guards.append(self.eff(pair, env, NORMAL, True))
            return _union([_generic(guards), _disj(arms)])
        if name in _EXISTS:
            dom = _generic([self.eff(d, env, NORMAL, False) for d in domains])
            body = _union([self.eff(a, env, NORMAL, formula) for a in args])
            return _union([dom, body])
        if name == "$SquareAct" and len(args) == 2:
            return _disj([self.eff(args[0], env, NORMAL, True), self.eff(args[1], env, UNCH, False)])
        if name == "$AngleAct" and len(args) == 2:
            return _union([
                self.eff(args[0], env, NORMAL, True),
                self.eff(args[1], env, PRIMED, False),
                self.eff(args[1], env, NORMAL, False),
            ])
        if name == "ENABLED":
            inner = _union([self.eff(a, env, NORMAL, True) for a in args])
            return Effect(read=inner.read, uncertain=inner.uncertain, opaque=inner.opaque)
        if name in ("$WF", "$SF") and len(args) == 2:
            return _generic([self.eff(args[0], env, NORMAL, False), self.eff(args[1], env, NORMAL, True)])
        sub_formula = name in _BOOL_CONNECTIVES or name in _TEMPORAL or name in ("$BoundedForall", "$UnboundedForall")
        effs = [self.eff(a, env, NORMAL, sub_formula) for a in args]
        effs += [self.eff(d, env, NORMAL, False) for d in domains]
        return _generic(effs)

    # ------------------------------------------------------------------
    # Standalone definition analysis
    # ------------------------------------------------------------------
    def definition_effect(self, uid: int) -> Effect:
        """Effect of a definition on its own (parameters unknown).

        A parameter used directly as a formula (``GroupStep(A) == A /\\ ...``) only
        makes the result uncertain for action-level definitions: a constant- or
        state-level definition cannot itself modify variables (call sites are
        analysed with the actual arguments).
        """
        env = ROOT_ENV.extend({p: UNKNOWN for p in self.tree.params(uid)})
        formula = (self.tree.level(uid) or 0) >= 2
        self.stack.append(uid)
        saved = self.strict_params
        self.strict_params = formula
        try:
            return self.eff(self.tree.body(uid), env, NORMAL, formula)
        finally:
            self.strict_params = saved
            self.stack.pop()

    def direct_calls(self, uid: int) -> list[str]:
        """Names of user-defined (non-standard, module-level) operators referenced in a body."""
        found: set[str] = set()
        seen_local: set[int] = {uid}

        def walk(n: ET.Element) -> None:
            for ch in n.iter():
                if ch.tag == "UserDefinedOpKindRef":
                    u = ref_uid(ch)
                    if u is None or self.is_std(u):
                        continue
                    if u in self.module_level_ops:
                        found.add(self.tree.name(u) or "")
                    elif u not in seen_local:  # LET definition / LAMBDA: look inside
                        seen_local.add(u)
                        b = self.tree.body(u)
                        if b is not None:
                            walk(b)

        body = self.tree.body(uid)
        if body is not None:
            walk(body)
        found.discard("")
        return sorted(found)

    # ------------------------------------------------------------------
    # Resolution helpers (patterns)
    # ------------------------------------------------------------------
    def resolve(self, e: ET.Element, env: Env, depth: int = 0) -> tuple[ET.Element, Env]:
        """Follow parameter/substitution bindings and constant 0-ary user operators."""
        while depth < MAX_PATTERN_DEPTH:
            depth += 1
            if e.tag == "LabelNode":
                b = first_child(e.find("body"))
                if b is None:
                    break
                e = b
                continue
            if e.tag != "OpApplNode" or operands(e):
                break
            ref = operator_ref(e)
            if ref is None:
                break
            uid = ref_uid(ref)
            if ref.tag in ("FormalParamNodeRef", "OpDeclNodeRef"):
                b = env.lookup(uid)
                if isinstance(b, ArgBinding):
                    e, env = b.elem, b.env
                    continue
                break
            if ref.tag == "UserDefinedOpKindRef" and not self.is_std(uid):
                if self.tree.arity(uid) == 0 and (self.tree.level(uid) or 0) == 0:
                    body = self.tree.body(uid)
                    if body is None:
                        break
                    e = body
                    continue
            break
        return e, env

    def var_of(self, e: ET.Element, env: Env) -> str | None:
        e, env = self.resolve(e, env)
        if e.tag != "OpApplNode" or operands(e):
            return None
        ref = operator_ref(e)
        if ref is None or ref.tag != "OpDeclNodeRef":
            return None
        uid = ref_uid(ref)
        if env.lookup(uid) is not None:
            return None
        if self.tree.decl_kind(uid) == VARIABLE_KIND:
            return self.tree.name(uid)
        return None

    def literal(self, e: ET.Element, env: Env) -> str | None:
        e, env = self.resolve(e, env)
        if e.tag == "StringNode":
            v = e.find("StringValue")
            return (v.text or "") if v is not None else ""
        if e.tag == "OpApplNode" and not operands(e):
            ref = operator_ref(e)
            if ref is not None and ref.tag == "OpDeclNodeRef":
                uid = ref_uid(ref)
                if env.lookup(uid) is None and self.tree.decl_kind(uid) == CONSTANT_KIND:
                    name = self.tree.name(uid)
                    if name in self.model_value_constants:
                        return name
        return None

    def literal_set(self, e: ET.Element, env: Env) -> list[str] | None:
        """Literals of a literal value, a ``{lits}`` set, or IF/CASE over literals."""
        e, env = self.resolve(e, env)
        lit = self.literal(e, env)
        if lit is not None:
            return [lit]
        name = self.appl_builtin(e)
        if name == "$IfThenElse":
            ops = operands(e)
            if len(ops) == 3:
                a = self.literal_set(ops[1], env)
                b = self.literal_set(ops[2], env)
                if a is not None and b is not None:
                    return a + b
            return None
        if name == "$Case":
            out: list[str] = []
            for pair in operands(e):
                ps = operands(pair)
                if len(ps) != 2:
                    return None
                v = self.literal_set(ps[1], env)
                if v is None:
                    return None
                out += v
            return out
        return None

    def index_key(self, e: ET.Element, env: Env) -> tuple:
        e2, env2 = self.resolve(e, env)
        if e2.tag == "OpApplNode" and not operands(e2):
            ref = operator_ref(e2)
            if ref is not None and ref.tag in ("FormalParamNodeRef", "OpDeclNodeRef", "UserDefinedOpKindRef"):
                return ("uid", ref_uid(ref))
        if e2.tag in ("NumeralNode", "StringNode"):
            return ("lit", e2.tag, ET.tostring(e2.find("IntValue") if e2.tag == "NumeralNode" else e2.find("StringValue")))
        return ("text", " ".join(self.elem_text(e2).split()))

    def conjuncts(self, e: ET.Element, env: Env, depth: int = 0) -> list[tuple[ET.Element, Env]]:
        """Flatten conjunctions (through LET, labels, instances, \\E bodies and operator calls)."""
        if depth > MAX_PATTERN_DEPTH:
            return [(e, env)]
        tag = e.tag
        if tag in ("LetInNode", "LabelNode"):
            b = first_child(e.find("body"))
            return self.conjuncts(b, env, depth + 1) if b is not None else []
        if tag == "SubstInNode":
            b = first_child(e.find("body"))
            return self.conjuncts(b, self.subst_env(e, env), depth + 1) if b is not None else []
        if tag != "OpApplNode":
            return [(e, env)]
        name = self.appl_builtin(e)
        if name in _CONJ:
            out = []
            for a in operands(e):
                out += self.conjuncts(a, env, depth + 1)
            return out
        if name in _EXISTS:
            groups = bound_groups(e)
            env2 = env.extend({s: BOUND for g in groups for s in g.symbols})
            out = []
            for a in operands(e):
                out += self.conjuncts(a, env2, depth + 1)
            return out
        ref = operator_ref(e)
        if ref is not None and ref.tag == "UserDefinedOpKindRef":
            uid = ref_uid(ref)
            if not self.is_std(uid) and uid not in self.stack and (self.tree.level(uid) or 0) >= 1:
                new_env = self._bind_call(uid, operands(e), env)  # type: ignore[arg-type]
                body = self.tree.body(uid)
                if body is not None:
                    self.stack.append(uid)  # type: ignore[arg-type]
                    try:
                        return self.conjuncts(body, new_env, depth + 1)
                    finally:
                        self.stack.pop()
        if ref is not None and ref.tag in ("FormalParamNodeRef", "OpDeclNodeRef") and not operands(e):
            b = env.lookup(ref_uid(ref))
            if isinstance(b, ArgBinding):
                return self.conjuncts(b.elem, b.env, depth + 1)
        return [(e, env)]

    def _bind_call(self, uid: int, args: list[ET.Element], env: Env, body_env: Env | None = None) -> Env:
        binds: dict = {}
        params = self.tree.params(uid)
        for p, a in zip(params, args):
            if a.tag == "OpArgNode":
                ref = first_child(a.find("argument"))
                binds[p] = OpBinding(ref, env) if ref is not None else UNKNOWN
            else:
                binds[p] = ArgBinding(a, env)
        for p in params[len(args):]:
            binds[p] = UNKNOWN
        return (body_env if body_env is not None else env).extend(binds)


# ==========================================================================
# Next tree
# ==========================================================================


class TreeBuilder:
    def __init__(self, an: Analyzer):
        self.an = an
        self.count = 0
        self.called: set[int] = set()  # user operators appearing as call nodes
        self.group_flags: dict[int, bool] = {}  # uid -> body is a pure choice among actions
        self.units: list[_Unit] = []

    def node_effect(self, node: ActionNode, e: ET.Element, env: Env) -> ActionNode:
        eff = self.an.eff(e, env, NORMAL, True)
        node.vars_read = sorted(eff.read)
        node.vars_primed = sorted(eff.primed)
        node.vars_unchanged = sorted(eff.unchanged)
        node.uncertain = eff.uncertain
        return node

    def leaf(self, e: ET.Element, env: Env) -> ActionNode:
        loc = loc_of(e)
        node = ActionNode(kind="leaf", text=self.an.text(loc), loc=loc)
        return self.node_effect(node, e, env)

    @staticmethod
    def structural(n: ActionNode) -> bool:
        return n.kind != "leaf"

    def flatten(self, e: ET.Element, names: set[str]) -> list[ET.Element]:
        out: list[ET.Element] = []
        for a in operands(e):
            if self.an.appl_builtin(a) in names and (level_of(a) or 0) >= 2:
                out += self.flatten(a, names)
            else:
                out.append(a)
        return out

    def bounds_text(self, e: ET.Element) -> str:
        an = self.an
        groups = bound_groups(e)
        if not groups:
            return ""
        first = an.tree.loc(groups[0].symbols[0]) if groups[0].symbols else None
        last_g = groups[-1]
        last = loc_of(last_g.domain) if last_g.domain is not None else (
            an.tree.loc(last_g.symbols[-1]) if last_g.symbols else None)
        if first is None or last is None or first.file != last.file:
            return ""
        src = an.files.get(first.file)
        if src is None:
            return ""
        line, col = first.line, first.col
        if groups[0].tuple:
            # Include the opening "<<" of a tuple of bound identifiers.
            lt = src.line(line)
            idx = src.index(line, col)
            k = lt.rfind("<<", 0, idx)
            if k >= 0 and lt[k + 2 : idx].strip() == "":
                col = src.column(line, k)
        return src.slice(line, col, last.end_line, last.end_col)

    def build(self, e: ET.Element, env: Env, depth: int, stack: tuple[int, ...]) -> ActionNode:
        an = self.an
        self.count += 1
        tag = e.tag
        if tag == "LabelNode":
            b = first_child(e.find("body"))
            if b is not None:
                return self.build(b, env, depth, stack)
        if tag == "SubstInNode":
            b = first_child(e.find("body"))
            if b is not None:
                return self.build(b, an.subst_env(e, env), depth, stack)
        if tag == "LetInNode":
            b = first_child(e.find("body"))
            if b is not None:
                inner = self.build(b, env, depth, stack)
                if self.structural(inner):
                    return inner
            return self.leaf(e, env)
        if tag != "OpApplNode" or self.count > MAX_TREE_NODES:
            return self.leaf(e, env)
        ref = operator_ref(e)
        if ref is None:
            return self.leaf(e, env)
        args = operands(e)
        level = level_of(e) or 0
        if ref.tag in ("FormalParamNodeRef", "OpDeclNodeRef") and not args:
            b = env.lookup(ref_uid(ref))
            if isinstance(b, ArgBinding):
                return self.build(b.elem, b.env, depth, stack)
            return self.leaf(e, env)
        if level < 2:
            return self.leaf(e, env)
        name = an.builtin_name(ref)
        if name in _DISJ:
            kids = [self.build(a, env, depth, stack) for a in self.flatten(e, _DISJ)]
            node = ActionNode(kind="or", text=an.elem_text(e), loc=loc_of(e), children=kids)
            return self.node_effect(node, e, env)
        if name in _CONJ:
            kids = [self.build(a, env, depth, stack) for a in self.flatten(e, _CONJ)]
            if any(self.structural(k) for k in kids):
                node = ActionNode(kind="and", text=an.elem_text(e), loc=loc_of(e), children=kids)
                return self.node_effect(node, e, env)
            return self.leaf(e, env)
        if name in _EXISTS:
            groups = bound_groups(e)
            env2 = env.extend({s: BOUND for g in groups for s in g.symbols})
            body = args[0] if args else None
            if body is not None:
                kid = self.build(body, env2, depth, stack)
                if self.structural(kid):
                    node = ActionNode(kind="exists", text=an.elem_text(e), bounds=self.bounds_text(e),
                                      loc=loc_of(e), children=[kid])
                    return self.node_effect(node, e, env)
            return self.leaf(e, env)
        target: tuple[int, Env] | None = None
        if ref.tag == "UserDefinedOpKindRef":
            uid = ref_uid(ref)
            if uid is not None and not an.is_std(uid):
                target = (uid, env)
        elif ref.tag in ("FormalParamNodeRef", "OpDeclNodeRef"):
            b = env.lookup(ref_uid(ref))
            if isinstance(b, OpBinding) and b.ref.tag == "UserDefinedOpKindRef":
                u = ref_uid(b.ref)
                if u is not None and not an.is_std(u):
                    target = (u, b.env)
        if target is not None:
            uid, body_base = target
            op_level = an.tree.level(uid) or 0
            if op_level >= 2 or level >= 2:
                self.called.add(uid)
                node = ActionNode(
                    kind="call",
                    text=an.elem_text(e),
                    name=an.tree.name(uid),
                    args=[an.elem_text(a) for a in args],
                    loc=loc_of(e),
                )
                if uid not in stack and depth < MAX_CALL_DEPTH and self.count <= MAX_TREE_NODES:
                    new_env = an._bind_call(uid, args, env, body_env=body_base)
                    body = an.tree.body(uid)
                    if body is not None:
                        node.children = [self.build(body, new_env, depth + 1, stack + (uid,))]
                        g = _is_choice(node.children[0])
                        self.group_flags[uid] = self.group_flags.get(uid, True) and g
                return self.node_effect(node, e, env)
        return self.leaf(e, env)

    # -- units for state machines ------------------------------------------
    def collect_units(self, node: ActionNode, elem_of: dict[int, tuple[ET.Element, Env]], ctx: list,
                      call_name: str | None) -> None:
        """Innermost calls (and leaves outside any call) with their conjunctive context."""
        if node.kind == "call":
            has_inner_call = _contains_call(node.children)
            if not has_inner_call:
                src = elem_of.get(id(node))
                if src is not None:
                    self.units.append(_Unit(node.name or "?", ctx + [src]))
                return
            for ch in node.children:
                self.collect_units(ch, elem_of, ctx, node.name)
            return
        if node.kind == "leaf":
            src = elem_of.get(id(node))
            if src is not None:
                self.units.append(_Unit(call_name if call_name is not None else node.text, ctx + [src]))
            return
        if node.kind == "and":
            leaves = [elem_of[id(c)] for c in node.children if c.kind == "leaf" and id(c) in elem_of]
            structural = [c for c in node.children if c.kind != "leaf"]
            for ch in structural:
                self.collect_units(ch, elem_of, ctx + leaves, call_name)
            return
        for ch in node.children:
            self.collect_units(ch, elem_of, ctx, call_name)


def _is_choice(n: ActionNode) -> bool:
    """True if ``n`` is a pure choice (\\/, \\E) whose alternatives all lead to named actions."""
    if n.kind == "call":
        return True
    if n.kind not in ("or", "exists"):
        return False

    def branch_ok(c: ActionNode) -> bool:
        if c.kind == "call":
            return True
        if c.kind in ("or", "exists"):
            return _is_choice(c)
        if c.kind == "and":
            return _contains_call(c.children)
        return False

    return all(branch_ok(c) for c in n.children)


def _contains_call(nodes: list[ActionNode]) -> bool:
    for n in nodes:
        if n.kind == "call" or _contains_call(n.children):
            return True
    return False


class _TrackingBuilder(TreeBuilder):
    """TreeBuilder that remembers the (element, env) of each produced node."""

    def __init__(self, an: Analyzer):
        super().__init__(an)
        self.elem_of: dict[int, tuple[ET.Element, Env]] = {}
        self._keep: list[ActionNode] = []

    def node_effect(self, node: ActionNode, e: ET.Element, env: Env) -> ActionNode:
        self.elem_of[id(node)] = (e, env)
        self._keep.append(node)
        return super().node_effect(node, e, env)


# ==========================================================================
# State machines
# ==========================================================================


class StateMachineFinder:
    def __init__(self, an: Analyzer, units: list[_Unit], init_sources: list[tuple[ET.Element, Env]],
                 variables: list[str]):
        self.an = an
        self.units = units
        self.init_sources = init_sources
        self.variables = variables

    # -- guards ------------------------------------------------------------
    def guards(self, conj: list[tuple[ET.Element, Env]], v: str) -> list[tuple[tuple | None, frozenset[str]]]:
        an = self.an
        out = []
        for e, env in conj:
            e, env = an.resolve(e, env)
            name = an.appl_builtin(e)
            ops = operands(e) if e.tag == "OpApplNode" else []
            if name == "=" and len(ops) == 2:
                for lhs, rhs in ((ops[0], ops[1]), (ops[1], ops[0])):
                    lit = an.literal(rhs, env)
                    if lit is None:
                        continue
                    k = self.subject(lhs, env, v)
                    if k is not False:
                        out.append((k, frozenset((lit,))))
                        break
            elif name == "\\in" and len(ops) == 2:
                lits = self.set_literals(ops[1], env)
                if lits is not None:
                    k = self.subject(ops[0], env, v)
                    if k is not False:
                        out.append((k, frozenset(lits)))
        return out

    def subject(self, e: ET.Element, env: Env, v: str):
        """None if ``e`` is ``v``; an index key if ``e`` is ``v[idx]``; False otherwise."""
        an = self.an
        if an.var_of(e, env) == v:
            return None
        e, env = an.resolve(e, env)
        if an.appl_builtin(e) == "$FcnApply":
            ops = operands(e)
            if len(ops) == 2 and an.var_of(ops[0], env) == v:
                return an.index_key(ops[1], env)
        return False

    def set_literals(self, e: ET.Element, env: Env) -> list[str] | None:
        an = self.an
        e, env = an.resolve(e, env)
        if an.appl_builtin(e) != "$SetEnumerate":
            return None
        out = []
        for a in operands(e):
            lit = an.literal(a, env)
            if lit is None:
                return None
            out.append(lit)
        return out

    # -- updates -----------------------------------------------------------
    def updates(self, e: ET.Element, env: Env, v: str, depth: int = 0) -> list[tuple] | None:
        """Possible new values of ``v``: list of (index key | None, state | SELF).

        ``[]`` = this formula does not constrain ``v``; ``None`` = unresolvable.
        """
        an = self.an
        eff = an.eff(e, env, NORMAL, True)
        if v not in eff.primed and v not in eff.unchanged:
            return [] if not eff.uncertain else None
        if depth > MAX_PATTERN_DEPTH:
            return None
        e, env = an.resolve(e, env)
        tag = e.tag
        if tag in ("LetInNode", "LabelNode"):
            b = first_child(e.find("body"))
            return self.updates(b, env, v, depth + 1) if b is not None else None
        if tag == "SubstInNode":
            b = first_child(e.find("body"))
            return self.updates(b, an.subst_env(e, env), v, depth + 1) if b is not None else None
        if tag != "OpApplNode":
            return None
        name = an.appl_builtin(e)
        ops = operands(e)
        if v in eff.unchanged and v not in eff.primed and name == "UNCHANGED":
            return [(None, SELF)]
        if name == "=" and len(ops) == 2:
            for lhs, rhs in ((ops[0], ops[1]), (ops[1], ops[0])):
                if self.is_primed_var(lhs, env, v):
                    return self.rhs_targets(rhs, env, v, depth + 1)
            return None
        if name == "\\in" and len(ops) == 2 and self.is_primed_var(ops[0], env, v):
            lits = self.set_literals(ops[1], env)
            return [(None, x) for x in lits] if lits is not None else None
        if name in _CONJ or name in _EXISTS:
            parts = []
            conj = an.conjuncts(e, env)
            for c, cenv in conj:
                u = self.updates(c, cenv, v, depth + 1)
                if u is None:
                    return None
                if u:
                    parts.append(u)
            return self.merge_conj(parts)
        if name == "$IfThenElse" and len(ops) == 3:
            if v in an.eff(ops[0], env, NORMAL, True).primed:
                return None
            return self.merge_branches([self.updates(ops[1], env, v, depth + 1), self.updates(ops[2], env, v, depth + 1)])
        if name == "$Case":
            branches = []
            for pair in ops:
                ps = operands(pair)
                if len(ps) != 2:
                    return None
                branches.append(self.updates(ps[1], env, v, depth + 1))
            return self.merge_branches(branches)
        if name in _DISJ:
            return self.merge_branches([self.updates(a, env, v, depth + 1) for a in ops])
        ref = operator_ref(e)
        if ref is not None and ref.tag == "UserDefinedOpKindRef" and not an.is_std(ref_uid(ref)):
            uid = ref_uid(ref)
            if uid in an.stack:
                return None
            body = an.tree.body(uid)
            if body is None:
                return None
            new_env = an._bind_call(uid, ops, env)  # type: ignore[arg-type]
            an.stack.append(uid)  # type: ignore[arg-type]
            try:
                return self.updates(body, new_env, v, depth + 1)
            finally:
                an.stack.pop()
        return None

    def is_primed_var(self, e: ET.Element, env: Env, v: str) -> bool:
        an = self.an
        e, env = an.resolve(e, env)
        if an.appl_builtin(e) != "'":
            return False
        ops = operands(e)
        return len(ops) == 1 and an.var_of(ops[0], env) == v

    def rhs_targets(self, e: ET.Element, env: Env, v: str, depth: int) -> list[tuple] | None:
        an = self.an
        if depth > MAX_PATTERN_DEPTH:
            return None
        e, env = an.resolve(e, env)
        lit = an.literal(e, env)
        if lit is not None:
            return [(None, lit)]
        name = an.appl_builtin(e)
        ops = operands(e) if e.tag == "OpApplNode" else []
        if name == "$Except" and len(ops) == 2 and an.var_of(ops[0], env) == v:
            pair = ops[1]
            pops = operands(pair)
            if an.appl_builtin(pair) != "$Pair" or len(pops) != 2:
                return None
            path = pops[0]
            comps = operands(path) if an.appl_builtin(path) == "$Seq" else []
            if len(comps) != 1:
                return None
            val = an.literal(pops[1], env)
            if val is None:
                return None
            return [(an.index_key(comps[0], env), val)]
        if name == "$IfThenElse" and len(ops) == 3:
            a = self.rhs_targets(ops[1], env, v, depth + 1)
            b = self.rhs_targets(ops[2], env, v, depth + 1)
            return a + b if a is not None and b is not None else None
        if name == "$Case":
            out: list[tuple] = []
            for pair in ops:
                ps = operands(pair)
                if len(ps) != 2:
                    return None
                t = self.rhs_targets(ps[1], env, v, depth + 1)
                if t is None:
                    return None
                out += t
            return out
        # ``v' = v`` keeps the value.
        if an.var_of(e, env) == v:
            return [(None, SELF)]
        return None

    @staticmethod
    def merge_conj(parts: list[list[tuple]]) -> list[tuple] | None:
        if not parts:
            return []
        if len(parts) == 1:
            return parts[0]
        first = sorted(set(parts[0]), key=repr)
        for p in parts[1:]:
            if sorted(set(p), key=repr) != first:
                return None
        return parts[0]

    @staticmethod
    def merge_branches(branches: list[list[tuple] | None]) -> list[tuple] | None:
        out: list[tuple] = []
        for b in branches:
            if b is None or b == []:
                return None  # a branch that leaves v unconstrained / unresolvable
            out += b
        return out

    # -- initial states ----------------------------------------------------
    def initial(self, v: str) -> list[str] | None:
        an = self.an
        found: list[str] | None = None
        for src, env in self.init_sources:
            for e, cenv in an.conjuncts(src, env):
                eff = an.eff(e, cenv, NORMAL, True)
                if v not in eff.read:
                    continue
                e2, env2 = an.resolve(e, cenv)
                name = an.appl_builtin(e2)
                ops = operands(e2) if e2.tag == "OpApplNode" else []
                vals: list[str] | None = None
                if name == "=" and len(ops) == 2:
                    for lhs, rhs in ((ops[0], ops[1]), (ops[1], ops[0])):
                        if an.var_of(lhs, env2) == v:
                            vals = self.init_values(rhs, env2)
                            break
                elif name == "\\in" and len(ops) == 2 and an.var_of(ops[0], env2) == v:
                    vals = self.set_literals(ops[1], env2)
                    if vals is None:
                        r, renv = an.resolve(ops[1], env2)
                        if an.appl_builtin(r) == "$SetOfFcns":
                            rops = operands(r)
                            if len(rops) == 2:
                                vals = self.set_literals(rops[1], renv)
                if vals is None:
                    continue
                if found is not None:
                    return None  # constrained twice: do not guess
                found = vals
        return found

    def init_values(self, e: ET.Element, env: Env) -> list[str] | None:
        an = self.an
        e, env = an.resolve(e, env)
        lits = an.literal_set(e, env)
        if lits is not None:
            return lits
        if an.appl_builtin(e) == "$FcnConstructor":
            groups = bound_groups(e)
            env2 = env.extend({s: BOUND for g in groups for s in g.symbols})
            ops = operands(e)
            if len(ops) == 1:
                return an.literal_set(ops[0], env2)
        return None

    # -- main --------------------------------------------------------------
    def find(self) -> list[StateMachine]:
        machines = []
        unit_conj: list[tuple[_Unit, list[tuple[ET.Element, Env]], Effect]] = []
        for u in self.units:
            conj: list[tuple[ET.Element, Env]] = []
            effs = []
            for e, env in u.sources:
                conj += self.an.conjuncts(e, env)
                effs.append(self.an.eff(e, env, NORMAL, True))
            unit_conj.append((u, conj, _union(effs)))
        for v in self.variables:
            sm = self.find_for(v, unit_conj)
            if sm is not None:
                machines.append(sm)
        return machines

    def find_for(self, v: str, unit_conj) -> StateMachine | None:
        transitions: set[tuple[str, str, str]] = set()
        states: set[str] = set()
        unresolved: set[str] = set()
        literal_seen = False
        indexed_flags: set[bool] = set()
        for u, conj, ueff in unit_conj:
            guards = self.guards(conj, v)
            if guards:
                literal_seen = True
                for _k, lits in guards:
                    states |= lits
            touched = v in ueff.primed or v in ueff.unchanged
            if not touched:
                if ueff.uncertain:
                    unresolved.add(u.name)
                continue
            parts = []
            bad = False
            for e, env in conj:
                up = self.updates(e, env, v)
                if up is None:
                    bad = True
                    break
                if up:
                    parts.append(up)
            targets = None if bad else self.merge_conj(parts)
            if targets is None:
                if v in ueff.primed:
                    unresolved.add(u.name)
                continue
            if not targets:
                if v in ueff.primed:
                    unresolved.add(u.name)
                continue
            lit_targets = [t for t in targets if t[1] != SELF]
            if lit_targets:
                literal_seen = True
                states |= {t[1] for t in lit_targets}
            keys = {t[0] for t in lit_targets}
            if len(keys) > 1:
                unresolved.add(u.name)
                continue
            key = next(iter(keys)) if keys else None
            if not lit_targets:
                # Only "unchanged": self-loops for non-indexed machines.
                srcs = [lits for k, lits in guards if k is None]
                if srcs:
                    sset = frozenset.intersection(*srcs)
                    for s in sset:
                        transitions.add((s, s, u.name))
                    indexed_flags.add(False)
                continue
            indexed_flags.add(key is not None)
            srcs = [lits for k, lits in guards if k == key]
            if not srcs:
                unresolved.add(u.name)
                continue
            sset = frozenset.intersection(*srcs)
            for s in sset:
                for _k, t in targets:
                    transitions.add((s, s if t == SELF else t, u.name))
        if not literal_seen or not transitions:
            return None
        init = self.initial(v)
        complete = not unresolved and len(indexed_flags) <= 1
        if init is None:
            complete = False
            init_list: list[str] = []
        else:
            init_list = sorted(set(init))
            states |= set(init_list)
        for s, t, _a in transitions:
            states |= {s, t}
        if len(states) < 2:
            return None
        outgoing = {s for s, _t, _a in transitions}
        return StateMachine(
            variable=v,
            indexed=True in indexed_flags,
            states=sorted(states),
            transitions=[Transition(s, t, a) for s, t, a in sorted(transitions)],
            initial=init_list,
            terminal=sorted(states - outgoing),
            complete=complete,
            unresolved_actions=sorted(unresolved),
        )


# ==========================================================================
# PlusCal (lexical, inside comments)
# ==========================================================================

_ALGO_RE = re.compile(r"--(fair\s+)?algorithm\s+([A-Za-z0-9_]+)")
_PROCESS_RE = re.compile(r"\b(fair\s*(\+)?\s+)?process\s*\(?\s*([A-Za-z0-9_]+)")
_LABEL_RE = re.compile(
    r"(?:^|[;{}]|\bbegin\b|\bdo\b|\bthen\b|\belse\b|\bor\b|\beither\b)\s*([A-Za-z_][A-Za-z0-9_]*)\s*:(?![=:])",
    re.MULTILINE,
)
_PCAL_KEYWORDS = {
    "begin", "end", "if", "then", "else", "elsif", "while", "do", "either", "or", "with", "await", "when",
    "skip", "goto", "call", "return", "print", "assert", "process", "procedure", "variables", "variable",
    "define", "macro", "algorithm", "fair",
}


def pluscal_info(src: SourceFile, comments: CommentIndex) -> PlusCalInfo | None:
    for c in comments.comments:
        if c.kind != "block":
            continue
        m = _ALGO_RE.search(c.body)
        if not m:
            continue
        algo = c.body[m.start():]
        # Remove nested line comments inside the algorithm text.
        algo_code = re.sub(r"\\\*[^\n]*", "", algo)
        processes: list[str] = []
        fair_processes: list[str] = []
        for pm in _PROCESS_RE.finditer(algo_code):
            name = pm.group(3)
            if name not in processes:
                processes.append(name)
                if pm.group(1):
                    fair_processes.append(name + (" (strong)" if pm.group(2) else ""))
        labels: list[str] = []
        for lm in _LABEL_RE.finditer(algo_code):
            lab = lm.group(1)
            if lab not in _PCAL_KEYWORDS and lab not in labels:
                labels.append(lab)
        # line of "--algorithm"
        before = c.body[: m.start()]
        line = c.start_line + before.count("\n")
        translated = bool(re.search(r"\\\*\s*BEGIN\s+TRANSLATION", src.text))
        return PlusCalInfo(
            algorithm=m.group(2),
            fair=bool(m.group(1)),
            processes=processes,
            fair_processes=fair_processes,
            labels=labels,
            loc_line=line,
            translated=translated,
        )
    return None


# ==========================================================================
# Driver
# ==========================================================================


def _lexical_extends(src: SourceFile, comments: CommentIndex, name: str | None = None,
                     mloc: Loc | None = None) -> list[str]:
    """Module names of the ``EXTENDS`` clause that directly follows a module header.

    (SANY's XML does not export the EXTENDS list.)  Comments and strings are ignored.
    """
    start = 1
    end = len(src.lines)
    if mloc is not None:
        start, end = mloc.line, min(mloc.end_line, end)
    code = "\n".join(comments.code_text(ln) for ln in range(start, end + 1))
    hdr = re.search(r"-{4,}\s*MODULE\s+" + (re.escape(name) if name else r"[A-Za-z0-9_]+") + r"\s*-{4,}", code)
    if hdr is None:
        return []
    m = re.match(r"\s*EXTENDS\s+([A-Za-z0-9_]+(?:\s*,\s*[A-Za-z0-9_]+)*)", code[hdr.end():])
    if not m:
        return []
    return [x.strip() for x in m.group(1).split(",")]


def _first_word(text: str) -> str:
    m = re.match(r"\s*([A-Z_]+)", text)
    return m.group(1) if m else ""


def _strip_local(text: str) -> tuple[bool, str]:
    m = re.match(r"LOCAL\b\s*", text)
    if m:
        return True, text[m.end():]
    return False, text


def _find_def_eq(text: str) -> int:
    """Index just after the ``==`` of a definition head (skipping comments/strings)."""
    i, n = 0, len(text)
    while i < n:
        if text.startswith("\\*", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("(*", i):
            depth = 0
            while i < n:
                if text.startswith("(*", i):
                    depth += 1
                    i += 2
                elif text.startswith("*)", i):
                    depth -= 1
                    i += 2
                    if depth == 0:
                        break
                else:
                    i += 1
            continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        if text.startswith("==", i):
            return i + 2
        i += 1
    return -1


# what may precede a declared name on its line for the comment above that line to be its own
_DECL_PREFIX = r"\s*(?:(?:CONSTANTS?|VARIABLES?)\s*)?(?:[A-Za-z_]\w*\s*(?:\(\s*_(?:\s*,\s*_)*\s*\))?\s*,\s*)*"


def _decl_items_on_line(code: str) -> int:
    code = re.sub(r"^\s*(CONSTANTS?|VARIABLES?)\b", "", code)
    depth = 0
    items = 0
    cur = ""
    for ch in code:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            if cur.strip():
                items += 1
            cur = ""
        else:
            cur += ch
    if cur.strip():
        items += 1
    return items


class _SpecBuilder:
    def __init__(self, path: str, cfg_path: str | None):
        self.path = path
        self.cfg_path = cfg_path
        self.diags: list[Diagnostic] = []

    def run(self) -> SpecIR:
        path = self.path
        root_name = Path(path).stem
        model: ModelConfig | None = None
        if self.cfg_path:
            try:
                model, cdiags = read_cfg(self.cfg_path)
                self.diags += cdiags
            except OSError as exc:
                self.diags.append(Diagnostic("error", f"Cannot read config: {exc}", self.cfg_path, source="tlaviz"))
        res = run_sany(path)
        sany_diags = list(res.diagnostics)
        if res.tree is None:
            spec = SpecIR(root=root_name, model=model, ok=False)
            mod = ModuleIR(name=root_name, path=os.path.abspath(path) if os.path.isfile(path) else None)
            try:
                src = SourceFile.read(path)
                ci = CommentIndex(src)
                mod.pluscal = pluscal_info(src, ci)
                mod.doc = self.module_doc(src, ci, root_name)
            except OSError:
                pass
            spec.modules[root_name] = mod
            spec.diagnostics = sany_diags + self.diags
            return spec
        tree = res.tree
        return self.build(tree, model, sany_diags, res.ok)

    # ------------------------------------------------------------------
    def module_doc(self, src: SourceFile, ci: CommentIndex, name: str) -> str | None:
        header = None
        pat = re.compile(r"^\s*-{4,}\s*MODULE\s+" + re.escape(name) + r"\b")
        for i, line in enumerate(src.lines, start=1):
            if pat.match(line):
                header = i
                break
        if header is None:
            return None
        j = header + 1
        while j <= len(src.lines) and ci.line_kind(j) == "blank":
            j += 1
        start = j
        while j <= len(src.lines) and ci.line_kind(j) == "comment":
            j += 1
        cs = [c for c in ci.comments if start <= c.start_line < j]
        if cs and not any(_is_marker_comment(c) for c in cs):
            return comment_text(cs)
        # Comment block directly above the header line.
        cs = ci.preceding_block(header)
        return comment_text(cs) if cs else None

    def build(self, tree: SanyTree, model: ModelConfig | None, sany_diags: list[Diagnostic], sany_ok: bool) -> SpecIR:
        spec_path = os.path.abspath(self.path)
        spec_dir = os.path.dirname(spec_path)
        root = tree.root_module or Path(self.path).stem
        # ---- classify modules -------------------------------------------------
        # A module is a *user* module when its source file (the file that SANY's
        # location names - for a nested module, the enclosing file) exists in
        # the spec directory; everything else came from the standard library.
        file_of: dict[str, str] = {}
        for mod in tree.module_order:
            mloc = tree.loc(tree.modules.get(mod))
            file_of[mod] = mloc.file if mloc is not None else mod
        user_files: dict[str, SourceFile] = {}  # file module name -> source
        std: set[str] = set()
        for mod in tree.module_order:
            fm = file_of[mod]
            if fm in user_files:
                continue
            fpath = spec_path if fm == root else os.path.join(spec_dir, fm + ".tla")
            if os.path.isfile(fpath):
                try:
                    user_files[fm] = SourceFile.read(fpath)
                except OSError:
                    pass
        user_mods = [m for m in tree.module_order if file_of[m] in user_files]
        std = {m for m in tree.module_order if file_of[m] not in user_files}
        an = Analyzer(tree, spec_path, user_files, std)
        if model is not None:
            mvs = set(model.model_values)
            an.model_value_constants = {c for c, v in model.constants.items() if v in mvs}
        comment_idx = {m: CommentIndex(s) for m, s in user_files.items()}
        owner = self.member_owners(an, user_mods, file_of)

        spec = SpecIR(root=root, model=model)
        spec.standard_modules = sorted(std)
        order = [root] + sorted(m for m in user_mods if m != root)
        def_uid: dict[int, Definition] = {}
        edges: set[tuple[str, str, str]] = set()
        for mname in order:
            if mname not in user_mods:
                continue
            fm = file_of[mname]
            mod = self.build_module(an, mname, fm, user_files[fm], comment_idx[fm], owner, def_uid, edges)
            spec.modules[mname] = mod
        spec.module_edges = sorted(edges)

        # ---- roles, next tree, state machines -------------------------------
        self.assign_roles_and_tree(an, spec, model, def_uid)
        self.dropped_labels = self.validate_labels(an, spec, def_uid)
        for mod in spec.modules.values():
            for d in mod.definitions:
                d.roles = sorted(set(d.roles)) if d.roles else [ir.ROLE_HELPER]
        spec.diagnostics = sany_diags + self.diags
        spec.ok = sany_ok and not any(d.severity == "error" for d in self.diags)
        # Private (non-field, never serialized) handle on the semantic tree for
        # tlaviz.english / tlaviz.review_static.  See AnalysisContext.
        object.__setattr__(spec, "_tlaviz_ctx", AnalysisContext(
            analyzer=an,
            defs={uid: d for uid, d in def_uid.items()},
            scope=getattr(self, "ctx_scope", {}),
            init_sources=getattr(self, "ctx_init_sources", []),
            next_uid=getattr(self, "ctx_next_uid", None),
            builder=getattr(self, "ctx_builder", None),
            cfg_path=self.cfg_path,
            dropped_labels=getattr(self, "dropped_labels", []),
        ))
        return spec

    # ------------------------------------------------------------------
    @staticmethod
    def member_owners(an: Analyzer, user_mods: list[str], file_of: dict[str, str]) -> dict[int, str]:
        """Module that textually contains each member (innermost module for nested modules)."""
        tree = an.tree
        best: dict[int, tuple[int, str]] = {}
        for m in user_mods:
            mloc = tree.loc(tree.modules.get(m))
            span = (mloc.end_line - mloc.line) if mloc is not None else 1 << 30
            for _tag, uid, elem in tree.module_members(m):
                loc = tree.loc(uid) if uid is not None else loc_of(elem)
                if loc is None or loc.file != file_of[m]:
                    continue
                if mloc is not None and not (mloc.line <= loc.line <= mloc.end_line):
                    continue
                key = uid if uid is not None else id(elem)
                cur = best.get(key)
                if cur is None or span < cur[0]:
                    best[key] = (span, m)
        return {k: v[1] for k, v in best.items()}

    def build_module(self, an: Analyzer, mname: str, fmod: str, src: SourceFile, ci: CommentIndex,
                     owner: dict[int, str], def_uid: dict[int, Definition], edges: set) -> ModuleIR:
        tree = an.tree
        mod = ModuleIR(name=mname, path=src.path)
        mod.doc = self.module_doc(src, ci, mname)
        if mname == fmod:
            mod.pluscal = pluscal_info(src, ci)
        mloc = tree.loc(tree.modules.get(mname))
        ext = [e for e in _lexical_extends(src, ci, mname, mloc) if e in tree.modules]
        mod.extends = ext
        for e in ext:
            edges.add((mname, e, "extends"))
        consts: list[tuple[Loc, Constant]] = []
        variables: list[tuple[Loc, Variable]] = []
        defs: list[tuple[Loc, int]] = []
        assumes: list[tuple[Loc, Assumption]] = []
        theorems: list[tuple[Loc, Theorem]] = []
        instances: list[tuple[Loc, Instance]] = []
        seen: set[int] = set()
        for tag, uid, elem in tree.module_members(mname):
            if uid is not None:
                if uid in seen:
                    continue
                seen.add(uid)
            if owner.get(uid if uid is not None else id(elem)) != mname:
                continue
            if tag == "OpDeclNodeRef":
                loc = tree.loc(uid)
                if loc is None or loc.file != fmod:
                    continue
                kind = tree.decl_kind(uid)
                name = tree.name(uid) or "?"
                doc, owner_ann = self.decl_doc(src, ci, loc)
                if kind == CONSTANT_KIND:
                    consts.append((loc, Constant(name=name, loc=loc, arity=tree.arity(uid), doc=doc)))
                elif kind == VARIABLE_KIND:
                    variables.append((loc, Variable(name=name, loc=loc, doc=doc, owner_annotation=owner_ann)))
            elif tag == "UserDefinedOpKindRef":
                loc = tree.loc(uid)
                name = tree.name(uid) or ""
                if (loc is None or loc.file != fmod or "!" in name or name == "LAMBDA"
                        or an.instanced_from(uid) is not None):
                    continue
                defs.append((loc, uid))  # type: ignore[arg-type]
            elif tag == "AssumeNodeRef":
                node = tree.node(uid)
                loc = tree.loc(uid)
                if node is None or loc is None or loc.file != fmod:
                    continue
                dref = node.find("definition/AssumeDefRef")
                aname = tree.name(ref_uid(dref)) if dref is not None else None
                assumes.append((loc, Assumption(loc=loc, source=src.slice_loc(loc), name=aname,
                                                doc=self.statement_doc(src, ci, loc))))
            elif tag == "TheoremNodeRef":
                node = tree.node(uid)
                loc = tree.loc(uid)
                if node is None or loc is None or loc.file != fmod:
                    continue
                dref = node.find("definition/TheoremDefRef")
                tname = tree.name(ref_uid(dref)) if dref is not None else None
                text = src.slice_loc(loc)
                kind = _first_word(text)
                if kind not in ("THEOREM", "LEMMA", "PROPOSITION", "COROLLARY"):
                    kind = "THEOREM"
                theorems.append((loc, Theorem(loc=loc, source=text, name=tname, kind=kind,
                                              doc=self.statement_doc(src, ci, loc))))
            elif tag == "InstanceNode":
                loc = loc_of(elem)
                if loc is None or loc.file != fmod:
                    continue
                inst = self.build_instance(an, elem, loc, src)
                instances.append((loc, inst))
                edges.add((mname, inst.module, "instance"))
        key = lambda t: (t[0].line, t[0].col)  # noqa: E731
        mod.constants = [c for _, c in sorted(consts, key=key)]
        mod.variables = [v for _, v in sorted(variables, key=key)]
        mod.assumptions = [a for _, a in sorted(assumes, key=key)]
        mod.theorems = [t for _, t in sorted(theorems, key=key)]
        mod.instances = [i for _, i in sorted(instances, key=key)]
        for loc, uid in sorted(defs, key=key):
            d = self.build_definition(an, uid, loc, src, ci)
            def_uid[uid] = d
            mod.definitions.append(d)
        mod.sections = self.sections(src, ci, mod, mloc if mname == fmod or mloc is None or mloc.file == fmod else None)
        return mod

    def statement_doc(self, src: SourceFile, ci: CommentIndex, loc: Loc) -> str | None:
        """Doc of a THEOREM / LEMMA / ... / ASSUME / AXIOM: the comment block directly above it
        (no blank line), else a trailing ``\\*`` comment on its first line."""
        pb = ci.preceding_block(loc.line)
        if pb:
            return comment_text(pb)
        tc = ci.trailing_line_comment(loc.line, src.index(loc.line, loc.col))
        return comment_text([tc]) if tc is not None else None

    def sections(self, src: SourceFile, ci: CommentIndex, mod: ModuleIR, mloc: Loc | None) -> list:
        """Comment blocks followed by a blank line (section headings), see ``ModuleIR.sections``."""
        if mloc is None:
            return []
        first, last = mloc.line + 1, mloc.end_line - 1
        spans = [(d.loc.line, d.loc.end_line) for d in mod.definitions] + \
                [(t.loc.line, t.loc.end_line) for t in mod.theorems] + \
                [(a.loc.line, a.loc.end_line) for a in mod.assumptions]
        out: list[tuple[int, str]] = []
        j = first
        while j <= last:
            if ci.line_kind(j) != "comment":
                j += 1
                continue
            a = j
            while j <= last and ci.line_kind(j) == "comment":
                j += 1
            b = j - 1
            if ci.line_kind(j) != "blank" or any(l1 < a and b < l2 for l1, l2 in spans):
                continue
            cs = [c for c in ci.comments if a <= c.start_line and c.end_line <= b]
            if not cs or any(_is_marker_comment(c) for c in cs):
                continue
            text = comment_text(cs)
            if text and "\n" not in text:
                text = text.strip("-=*~ \t") or None  # "---- Client ----" -> "Client"
            if text and text != mod.doc:
                out.append((a, text))
        result = []
        for i, (line, text) in enumerate(out):
            nxt = out[i + 1][0] if i + 1 < len(out) else last + 1
            names: list[str] = []
            for d in mod.definitions:
                if not line < d.loc.line < nxt:
                    continue
                if names and d.doc is not None:
                    break  # the next commented definition starts a new group
                names.append(d.name)
            result.append((line, text, names))
        return result

    def build_instance(self, an: Analyzer, elem: ET.Element, loc: Loc, src: SourceFile) -> Instance:
        tree = an.tree
        text = src.slice_loc(loc)
        local, _ = _strip_local(text)
        name_el = elem.find("uniquename")
        inst = Instance(
            module=(elem.findtext("module") or "").strip(),
            loc=loc,
            name=(name_el.text or "").strip() if name_el is not None else None,
            local=local,
            source=text,
        )
        ps = elem.find("params")
        if ps is not None:
            for r in ps.findall("FormalParamNodeRef"):
                u = ref_uid(r)
                inst.params.append(Param(tree.name(u) or "?", tree.arity(u)))
        subs: dict[str, str] = {}
        substs = elem.find("substs")
        if substs is not None:
            for s in substs.findall("Subst"):
                d = s.find("OpDeclNodeRef")
                dname = tree.name(ref_uid(d)) if d is not None else None
                val = None
                for ch in s:
                    if ch.tag != "OpDeclNodeRef":
                        val = ch
                if not dname or val is None:
                    continue
                vloc = loc_of(val)
                if vloc is None or vloc == loc:
                    # Implicit substitution (same name in the instantiating module).
                    ref = operator_ref(val) if val.tag == "OpApplNode" else first_child(val.find("argument"))
                    vtext = (tree.name(ref_uid(ref)) if ref is not None else None) or dname
                else:
                    vtext = an.text(vloc)
                subs[dname] = vtext
        inst.substitutions = dict(sorted(subs.items()))
        return inst

    def decl_doc(self, src: SourceFile, ci: CommentIndex, loc: Loc) -> tuple[str | None, str | None]:
        """(doc, ``@tlaviz owner:`` annotation) of one declared name.

        Own comment first: a trailing ``\\*`` comment when the name is alone on its line,
        else the comment block directly above its line when only declared names (or the
        keyword) precede it there.  Otherwise (and for whatever the own comment lacks) the
        comment block directly above the CONSTANTS / VARIABLES keyword of its declaration,
        which thus applies to every name of that declaration."""
        code = ci.code_text(loc.line)
        single = _decl_items_on_line(code) == 1
        before = code[: src.index(loc.line, loc.col)]
        own: list[_Comment] = []
        if single:
            tc = ci.trailing_line_comment(loc.line, src.index(loc.line, loc.end_col) + 1)
            if tc is not None:
                own = [tc]
        if not own and re.fullmatch(_DECL_PREFIX, before):
            own = ci.preceding_block(loc.line)
        doc = comment_text(own) if own else None
        owner = annotation_of(own, "owner") if own else None
        if doc is None or owner is None:
            kw = self.decl_keyword_line(ci, loc.line)
            group = ci.preceding_block(kw) if kw is not None and kw != loc.line else []
            if group:
                doc = doc if doc is not None else comment_text(group)
                owner = owner if owner is not None else annotation_of(group, "owner")
        return doc, owner

    @staticmethod
    def decl_keyword_line(ci: CommentIndex, line: int) -> int | None:
        """Line of the CONSTANTS / VARIABLES keyword whose declaration list contains ``line``."""
        j = line
        while j >= 1 and line - j < 500:
            kind = ci.line_kind(j)
            if kind == "code":
                ct = ci.code_text(j)
                if re.search(r"\b(?:CONSTANTS?|VARIABLES?)\b", ct):
                    return j
                if j != line and not re.fullmatch(r"[\s\w,()]*", ct):
                    return None
            j -= 1
        return None

    def build_definition(self, an: Analyzer, uid: int, loc: Loc, src: SourceFile, ci: CommentIndex) -> Definition:
        tree = an.tree
        source = src.slice_loc(loc)
        local, rest = _strip_local(source)
        eq = _find_def_eq(source)
        body_source = source[eq:].strip() if eq >= 0 else ""
        body = tree.body(uid)
        is_function = an.appl_builtin(body) in ("$RecursiveFcnSpec", "$NonRecursiveFcnSpec") if body is not None else False
        recursive = tree.is_recursive(uid) or (body is not None and an.appl_builtin(body) == "$RecursiveFcnSpec")
        lvl = tree.level(uid) or 0
        params = [Param(tree.name(p) or "?", tree.arity(p)) for p in tree.params(uid)]
        doc_comments = ci.preceding_block(loc.line)
        doc = comment_text(doc_comments) if doc_comments else None
        label = label_template_of(doc_comments) if doc_comments else None
        actor_ann = annotation_of(doc_comments, "actor") if doc_comments else None
        eq_line_idx = src.index(loc.line, loc.col)
        tc = ci.trailing_line_comment(loc.line, eq_line_idx)
        if doc is None and tc is not None:
            doc = comment_text([tc])
        if label is None and tc is not None:
            label = label_template_of([tc])
        if actor_ann is None and tc is not None:
            actor_ann = annotation_of([tc], "actor")
        eff = an.definition_effect(uid)
        return Definition(
            name=tree.name(uid) or "?",
            loc=loc,
            level=Level(max(0, min(3, lvl))),
            params=params,
            source=source,
            body_source=body_source,
            doc=doc,
            local=local,
            recursive=recursive,
            is_function=is_function,
            calls=an.direct_calls(uid),
            vars_read=sorted(eff.read),
            vars_primed=sorted(eff.primed),
            vars_unchanged=sorted(eff.unchanged),
            uncertain=eff.uncertain,
            label_template=label,
            actor_annotation=actor_ann,
        )

    # ------------------------------------------------------------------
    def root_scope(self, an: Analyzer, root: str) -> dict[str, int]:
        """Operator names visible in the root module -> UID (module-level user definitions)."""
        out: dict[str, int] = {}
        for tag, uid, _ in an.tree.module_members(root):
            if tag == "UserDefinedOpKindRef" and uid is not None:
                name = an.tree.name(uid)
                if name and name not in out:
                    out[name] = uid
        return out

    def assign_roles_and_tree(self, an: Analyzer, spec: SpecIR, model: ModelConfig | None,
                              def_uid: dict[int, Definition]) -> None:
        tree = an.tree
        scope = self.root_scope(an, spec.root)
        roles: dict[int, set[str]] = {}

        def add(uid: int | None, role: str) -> None:
            if uid is not None:
                roles.setdefault(uid, set()).add(role)

        def lookup(name: str | None, what: str) -> int | None:
            if not name:
                return None
            uid = scope.get(name)
            if uid is None or an.is_std(uid):
                self.diags.append(Diagnostic("warning", f"{what} '{name}' named in the config is not a definition of "
                                             f"module {spec.root}", self.cfg_path, source="tlaviz"))
                return None
            return uid

        init_sources: list[tuple[ET.Element, Env]] = []
        next_expr: tuple[ET.Element, Env] | None = None

        def decompose(e: ET.Element, env: Env, depth: int = 0) -> bool:
            """Decompose a temporal spec formula; returns True if a [][N]_v was found."""
            nonlocal next_expr
            if depth > 16:
                return False
            found = False
            for c, cenv in self.spec_conjuncts(an, e, env):
                ref = operator_ref(c) if c.tag == "OpApplNode" else None
                bname = an.appl_builtin(c)
                if ref is not None and ref.tag == "UserDefinedOpKindRef" and not an.is_std(ref_uid(ref)):
                    uid = ref_uid(ref)
                    lvl = tree.level(uid) or 0
                    if lvl <= 1:
                        add(uid, ir.ROLE_INIT)
                        init_sources.append((c, cenv))
                    elif lvl == 3:
                        body = tree.body(uid)
                        if body is not None and decompose(body, an._bind_call(uid, operands(c), cenv), depth + 1):  # type: ignore[arg-type]
                            add(uid, ir.ROLE_SPEC)
                            found = True
                        elif body is not None and self.contains_fairness(an, body):
                            add(uid, ir.ROLE_FAIRNESS)
                    continue
                if bname == "[]":
                    ops = operands(c)
                    if len(ops) == 1 and an.appl_builtin(ops[0]) == "$SquareAct":
                        n_e, v_e = operands(ops[0])[:2]
                        if next_expr is None:
                            next_expr = (n_e, cenv)
                        nref = operator_ref(n_e) if n_e.tag == "OpApplNode" else None
                        if nref is not None and nref.tag == "UserDefinedOpKindRef" and not operands(n_e):
                            add(ref_uid(nref), ir.ROLE_NEXT)
                        self.mark_vars_tuple(an, v_e, add)
                        found = True
                    continue
                if bname in ("$WF", "$SF"):
                    ops = operands(c)
                    if ops:
                        self.mark_vars_tuple(an, ops[0], add)
                    continue
                if (level_of(c) or 0) <= 1:
                    init_sources.append((c, cenv))
            return found

        spec_uid = init_uid = next_uid = None
        if model is not None:
            spec_uid = lookup(model.specification, "SPECIFICATION")
            init_uid = lookup(model.init, "INIT")
            next_uid = lookup(model.next, "NEXT")
            for n in model.invariants:
                add(lookup(n, "INVARIANT"), ir.ROLE_INVARIANT)
            for n in model.properties:
                add(lookup(n, "PROPERTY"), ir.ROLE_PROPERTY)
            for n in model.constraints:
                add(lookup(n, "CONSTRAINT"), ir.ROLE_CONSTRAINT)
            for n in model.action_constraints:
                add(lookup(n, "ACTION_CONSTRAINT"), ir.ROLE_ACTION_CONSTRAINT)
            for n in (model.symmetry, model.view, model.alias, model.postcondition):
                if n:
                    lookup(n, "Definition")
            for n in model.overrides.values():
                lookup(n.split()[-1], "Override")
        else:
            cand = scope.get("Spec")
            if cand is not None and not an.is_std(cand) and tree.level(cand) == 3:
                spec_uid = cand
            else:
                cand = scope.get("Init")
                if cand is not None and not an.is_std(cand) and (tree.level(cand) or 0) <= 1:
                    init_uid = cand
                cand = scope.get("Next")
                if cand is not None and not an.is_std(cand) and tree.level(cand) == 2:
                    next_uid = cand
        if spec_uid is not None:
            add(spec_uid, ir.ROLE_SPEC)
            body = tree.body(spec_uid)
            if body is not None:
                decompose(body, ROOT_ENV)
        if init_uid is not None:
            add(init_uid, ir.ROLE_INIT)
            body = tree.body(init_uid)
            if body is not None:
                init_sources = [(body, ROOT_ENV)]
        if next_uid is not None:
            add(next_uid, ir.ROLE_NEXT)
            body = tree.body(next_uid)
            if body is not None:
                next_expr = (body, ROOT_ENV)
        elif next_expr is not None:
            # Next given through the spec formula: expand a named operator's body.
            n_e, n_env = next_expr
            nref = operator_ref(n_e) if n_e.tag == "OpApplNode" else None
            if nref is not None and nref.tag == "UserDefinedOpKindRef" and not operands(n_e):
                nb = tree.body(ref_uid(nref))
                if nb is not None:
                    next_uid = ref_uid(nref)
                    next_expr = (nb, n_env)
        # Temporal definitions: "Init /\\ [][Next]_v /\\ ..." shapes are specs, those
        # built from WF_/SF_ (without [][..]_v) are fairness conditions.
        for uid in sorted(def_uid):
            if (tree.level(uid) or 0) != 3 or an.is_std(uid):
                continue
            body = tree.body(uid)
            if body is None:
                continue
            if all(self.spec_shape(an, body, ROOT_ENV, 0)):
                add(uid, ir.ROLE_SPEC)
            elif self.contains_fairness(an, body):
                add(uid, ir.ROLE_FAIRNESS)
        # type invariants (name based)
        has_cfg_invariants = model is not None and bool(model.invariants)
        for name in TYPE_INVARIANT_NAMES:
            uid = scope.get(name)
            if uid is None or an.is_std(uid) or (tree.level(uid) or 0) > 1:
                continue
            if not has_cfg_invariants or ir.ROLE_INVARIANT in roles.get(uid, set()):
                add(uid, ir.ROLE_TYPE_INVARIANT)

        # ---- next tree -------------------------------------------------------
        if next_expr is not None:
            builder = _TrackingBuilder(an)
            stack: tuple[int, ...] = (next_uid,) if next_uid is not None else ()
            spec.next_tree = builder.build(next_expr[0], next_expr[1], 0, stack)
            # Operators called in the tree are actions (or action groups when their
            # body is a pure choice among other actions); action-level operators they
            # reference otherwise (e.g. a conjunct used inside an IF) are fragments.
            todo = sorted(builder.called)
            seen_actions: set[int] = set()
            in_tree: set[int] = set()
            while todo:
                uid = todo.pop()
                if uid in seen_actions:
                    continue
                seen_actions.add(uid)
                in_tree.add(uid)
                if uid != next_uid:
                    group = builder.group_flags.get(uid)
                    add(uid, ir.ROLE_ACTION_GROUP if group else ir.ROLE_ACTION)
                orig = self.instance_original(an, uid)
                if orig is not None:
                    builder.group_flags.setdefault(orig, builder.group_flags.get(uid, False))
                    todo.append(orig)
            frag_todo = sorted(in_tree)
            seen_frag: set[int] = set(in_tree)
            while frag_todo:
                uid = frag_todo.pop()
                for callee in self.referenced_ops(an, uid):
                    if callee in seen_frag or (tree.level(callee) or 0) != 2:
                        continue
                    seen_frag.add(callee)
                    add(callee, ir.ROLE_ACTION_FRAGMENT)
                    frag_todo.append(callee)
            builder.collect_units(spec.next_tree, builder.elem_of, [], None)
            self.ctx_builder = builder
            root_mod = spec.modules.get(spec.root)
            variables = sorted({v.name for m in spec.modules.values() for v in m.variables
                                if m.name == spec.root or m.name in self.visible_modules(spec)})
            if root_mod is not None:
                finder = StateMachineFinder(an, builder.units, init_sources, variables)
                spec.state_machines = finder.find()
        for uid, rs in roles.items():
            d = def_uid.get(uid)
            if d is not None:
                d.roles = sorted(rs)
        self.ctx_init_sources = init_sources
        self.ctx_next_uid = next_uid
        self.ctx_scope = scope

    @staticmethod
    def referenced_ops(an: Analyzer, uid: int) -> list[int]:
        """Module-level user operators referenced in the body of ``uid`` (incl. LET bodies)."""
        out: set[int] = set()
        seen: set[int] = {uid}
        todo = [an.tree.body(uid)]
        while todo:
            b = todo.pop()
            if b is None:
                continue
            for ch in b.iter("UserDefinedOpKindRef"):
                u = ref_uid(ch)
                if u is None or an.is_std(u) or u in seen:
                    continue
                seen.add(u)
                if u in an.module_level_ops:
                    out.add(u)
                else:
                    todo.append(an.tree.body(u))
        return sorted(out)

    _PLACEHOLDER_RE = re.compile(r"\{([A-Za-z_][A-Za-z0-9_]*)((?:\.[A-Za-z_][A-Za-z0-9_]*)*)\}")

    def validate_labels(self, an: Analyzer, spec: SpecIR, def_uid: dict) -> list[tuple[str, str, str]]:
        """Drop label templates naming something that is neither a parameter nor \\E-bound in Next."""
        bound: dict[str, set[str]] = {}
        builder = getattr(self, "ctx_builder", None)

        def walk(n: ActionNode, names: set[str]) -> None:
            if n.kind == "exists" and builder is not None and id(n) in builder.elem_of:
                elem = builder.elem_of[id(n)][0]
                names = names | {an.tree.name(x) or "" for g in bound_groups(elem) for x in g.symbols}
            if n.kind == "call" and n.name:
                bound.setdefault(n.name, set()).update(names)
            for c in n.children:
                walk(c, names)

        if spec.next_tree is not None:
            walk(spec.next_tree, set())
        dropped = []
        for _uid, d in sorted(def_uid.items()):
            if not d.label_template:
                continue
            allowed = {p.name for p in d.params} | bound.get(d.name, set())
            unknown = [m.group(1) for m in self._PLACEHOLDER_RE.finditer(d.label_template)
                       if m.group(1) not in allowed]
            if unknown:
                dropped.append((d.name, unknown[0], d.label_template))
                d.label_template = None
        return dropped

    def visible_modules(self, spec: SpecIR) -> set[str]:
        """User modules EXTENDed (transitively) by the root module."""
        out: set[str] = set()
        todo = [spec.root]
        while todo:
            m = todo.pop()
            mod = spec.modules.get(m)
            if mod is None:
                continue
            for e in mod.extends:
                if e not in out:
                    out.add(e)
                    todo.append(e)
        return out

    def instance_original(self, an: Analyzer, uid: int) -> int | None:
        name = an.tree.name(uid) or ""
        mod = an.instanced_from(uid)
        if not mod or mod not in an.tree.modules:
            return None
        base = name.split("!")[-1]
        for tag, u, _ in an.tree.module_members(mod):
            if tag == "UserDefinedOpKindRef" and u is not None and an.tree.name(u) == base and not an.is_std(u):
                return u
        return None

    @staticmethod
    def spec_conjuncts(an: Analyzer, e: ET.Element, env: Env) -> list[tuple[ET.Element, Env]]:
        out: list[tuple[ET.Element, Env]] = []
        stack = [(e, env)]
        while stack:
            x, xenv = stack.pop(0)
            if x.tag == "LabelNode":
                b = first_child(x.find("body"))
                if b is not None:
                    stack.insert(0, (b, xenv))
                continue
            if an.appl_builtin(x) in _CONJ:
                stack = [(a, xenv) for a in operands(x)] + stack
                continue
            out.append((x, xenv))
        return out

    def spec_shape(self, an: Analyzer, e: ET.Element, env: Env, depth: int) -> tuple[bool, bool]:
        """(contains ``[][A]_v``, contains a state-level conjunct) for a conjunction."""
        square = init = False
        if depth > 16:
            return square, init
        for c, cenv in self.spec_conjuncts(an, e, env):
            if an.appl_builtin(c) == "[]":
                ops = operands(c)
                if len(ops) == 1 and an.appl_builtin(ops[0]) == "$SquareAct":
                    square = True
                continue
            if (level_of(c) or 0) <= 1:
                init = True
                continue
            ref = operator_ref(c) if c.tag == "OpApplNode" else None
            if ref is not None and ref.tag == "UserDefinedOpKindRef":
                uid = ref_uid(ref)
                if not an.is_std(uid) and (an.tree.level(uid) or 0) == 3:
                    b = an.tree.body(uid)
                    if b is not None:
                        sq, it = self.spec_shape(an, b, cenv, depth + 1)
                        square, init = square or sq, init or it
        return square, init

    @staticmethod
    def contains_fairness(an: Analyzer, e: ET.Element) -> bool:
        for n in e.iter("BuiltInKindRef"):
            if an.builtin_name(n) in ("$WF", "$SF"):
                return True
        for n in e.iter("UserDefinedOpKindRef"):
            uid = ref_uid(n)
            if uid is not None and not an.is_std(uid) and uid not in an.stack:
                body = an.tree.body(uid)
                if body is not None:
                    an.stack.append(uid)
                    try:
                        if _SpecBuilder.contains_fairness(an, body):
                            return True
                    finally:
                        an.stack.pop()
        return False

    @staticmethod
    def mark_vars_tuple(an: Analyzer, v: ET.Element, add) -> None:
        ref = operator_ref(v) if v.tag == "OpApplNode" else None
        if ref is not None and ref.tag == "UserDefinedOpKindRef" and not operands(v) and not an.is_std(ref_uid(ref)):
            add(ref_uid(ref), ir.ROLE_VARS_TUPLE)


@dataclass
class AnalysisContext:
    """Semantic-tree handle attached to a SpecIR produced by :func:`analyze`.

    Stored as the private attribute ``spec._tlaviz_ctx`` (not a dataclass field,
    so it is never serialized and does not affect equality).  Use
    :func:`analysis_context` to obtain it.
    """

    analyzer: Analyzer
    defs: dict[int, Definition]  # UID -> Definition (all user modules)
    scope: dict[str, int]  # names visible in the root module -> UID
    init_sources: list  # [(element, Env)] making up the initial predicate
    next_uid: int | None
    builder: TreeBuilder | None  # Next-tree builder (elem_of / units)
    cfg_path: str | None
    # (definition, unknown name, template) of @tlaviz label templates that were dropped
    dropped_labels: list = field(default_factory=list)

    def uid_of(self, name: str) -> int | None:
        uid = self.scope.get(name)
        if uid is not None and uid in self.defs:
            return uid
        for u, d in sorted(self.defs.items()):
            if d.name == name:
                return u
        return uid


def analysis_context(spec: SpecIR) -> AnalysisContext | None:
    """The semantic context of ``spec``; re-analyzes the files when it is missing.

    Returns None when SANY could not produce a semantic tree.
    """
    ctx = getattr(spec, "_tlaviz_ctx", None)
    if ctx is not None:
        return ctx
    root = spec.modules.get(spec.root)
    if root is None or not root.path:
        return None
    fresh = analyze(root.path, spec.model.path if spec.model is not None else None)
    ctx = getattr(fresh, "_tlaviz_ctx", None)
    if ctx is not None:
        object.__setattr__(spec, "_tlaviz_ctx", ctx)
    return ctx


def analyze(path: str, cfg_path: str | None = None) -> SpecIR:
    """Analyze a TLA+ specification (and its model config) into a :class:`SpecIR`.

    ``cfg_path`` defaults to ``<Spec>.cfg`` next to the spec when it exists.
    Never raises for problems in the spec: they are reported in
    ``SpecIR.diagnostics`` with ``ok=False``.
    """
    if cfg_path is None:
        cfg_path = default_cfg(path)
    return _SpecBuilder(path, cfg_path).run()
