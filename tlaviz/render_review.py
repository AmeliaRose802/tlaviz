"""Reviewer's guide: a plain-English Markdown report for engineers who do not know TLA+.

The guide answers two questions, top to bottom, in a few minutes of reading:

1. *What does this model describe?*  (the things, the state, what can happen)
2. *Which rules must always hold, were they really checked, and do they mean
   anything?*  (invariant cards with status chips, vacuity, violation story)

Everything is deterministic: English comes from :mod:`tlaviz.english` (fixed
rules, verbatim TLA+ when no rule applies), findings from
:mod:`tlaviz.review_static` / :mod:`tlaviz.review`, numbers from TLC.  TLA+ source
only appears inside collapsed ``<details>`` blocks.  When a fact is unknown
(e.g. the model checker was not run) the guide says so instead of guessing.
"""

from __future__ import annotations

import contextlib
import os
import re
from collections.abc import Callable, Iterable

from tlaviz import mermaid
from tlaviz.ir import (
    ROLE_ACTION,
    ROLE_INVARIANT,
    ROLE_PROPERTY,
    ROLE_TYPE_INVARIANT,
    ROLE_VARS_TUPLE,
    Definition,
    SpecIR,
)
from tlaviz.friendly import LEGEND as VALUE_LEGEND
from tlaviz.friendly import friendly_type, friendly_value, model_value_sets
from tlaviz.render_md import alert, code, doc_markdown_lines, fence, table
from tlaviz.results import TLCResult
from tlaviz.review_types import (
    ActionSummary,
    Finding,
    InductivenessResult,
    Prose,
    ReviewReport,
    TrustQuestion,
    VacuityResult,
    VariableSummary,
)

# ---------------------------------------------------------------------------
# Prose → Markdown
# ---------------------------------------------------------------------------

# {{path:<kind>:<name>|<path text>}} - a path into a value (``nextSeq[client]``) shown as one code span
# linked to its base name; {{<kind>:<name>}} - a name; `code` - verbatim TLA+ / literal value.
_MARKUP = re.compile(r"\{\{path:(def|var|const|action|bound):([^|}]*)\|(.*?)\}\}(?!\})"
                     r"|\{\{(def|var|const|action):([^}]*)\}\}|`([^`]*)`")
_MD_SPECIAL = re.compile(r"([\\*_\[\]<>#|~])")

Linker = Callable[[str, str], str | None]  # (kind, name) -> anchor or None


def _default_linker(kind: str, name: str) -> str | None:
    if kind == "var":
        return f"var-{name}"
    if kind in ("def", "action"):
        return f"def-{name}"
    return None


def _plain(text: str) -> str:
    """Escape plain text so Markdown renders it literally."""
    text = text.replace("&", "&amp;")
    return _MD_SPECIAL.sub(lambda m: {"<": "&lt;", ">": "&gt;"}.get(m.group(1), "\\" + m.group(1)), text)


def markup_to_markdown(text: str, linker: Linker | None = _default_linker) -> str:
    """Render one line of inline markup (``{{var:x}}``, `` `code` ``, plain text)."""
    text = " ".join(text.split())
    out: list[str] = []
    pos = 0
    for m in _MARKUP.finditer(text):
        out.append(_plain(text[pos:m.start()]))
        if m.group(1):  # path: never split, linked to the base name
            kind, name, path = m.group(1), m.group(2), m.group(3)
            anchor = linker(kind, name) if linker else None
            out.append(f"[{code(path)}](#{anchor})" if anchor else code(path))
        elif m.group(4):
            kind, name = m.group(4), m.group(5)
            anchor = linker(kind, name) if linker else None
            out.append(f"[{code(name)}](#{anchor})" if anchor else code(name))
            suffix = getattr(linker, "suffix", None)
            if suffix is not None:
                out.append(suffix(kind, name))
        else:
            out.append(code(m.group(6)))
        pos = m.end()
    out.append(_plain(text[pos:]))
    return "".join(out)


def prose_text(p: Prose, linker: Linker | None = _default_linker) -> str:
    """The node's own sentence as inline Markdown (children not included)."""
    text = markup_to_markdown(p.text, linker)
    if p.fallback:
        text += " *(shown as TLA+: no plain-English rule for this part)*"
    return text


def prose_to_markdown(p: Prose, *, depth: int = 0, linker: Linker | None = _default_linker) -> str:
    """A Prose tree as a nested Markdown bullet list (the root is one bullet at ``depth``).

    Nodes with a logical ``role`` are laid out unambiguously: an ``if`` node becomes
    "**If** <condition> **then** <consequence>" - on one line when both are short, else the
    condition's parts as an indented list ("and"/"or" before the 2nd and later parts) and the
    **then** part as a separate paragraph of the same list item (never a sibling of the
    condition's items); ``not`` reads "It is **not** the case that ...".
    """
    return "\n".join(_prose_lines(p, depth, linker))


_JOINER = {"all": "and", "any": "or"}
_LIST_HEAD = {"all": "all of these hold:", "any": "at least one of these holds:"}
_HEADER_ONLY = re.compile(r"^\s*(then|otherwise|else|if)?\s*:?\s*$", re.I)


def _strip_word(text: str, words: tuple[str, ...]) -> str:
    t = text.strip()
    for w in words:
        if t.lower().startswith(w + " "):
            return t[len(w) + 1:].lstrip()
        if t.lower() == w or t.lower() == w + ":":
            return ""
    return t


def _part_lines(p: Prose, depth: int, linker: Linker | None, joiner: str | None = None) -> list[str]:
    """Lines of one bullet item (and its sub-items), optionally prefixed with "and"/"or"."""
    lines = _prose_lines(p, depth, linker)
    if joiner and lines:
        pad = "  " * depth + "- "
        rest = lines[0][len(pad):]
        if not rest.startswith("**"):  # keep **If** / **not** emphasis as is
            rest = _lower_first(rest) or rest
        lines[0] = pad + f"*{joiner}* " + rest
    return lines


def _lower_first(text: str | None) -> str | None:
    """'At least one ...' -> 'at least one ...' (mid-sentence); keeps links, code and acronyms."""
    if not text or not text[:1].isupper() or text[1:2].isupper():
        return text
    return text[:1].lower() + text[1:]


def _inline(p: Prose, linker: Linker | None) -> str | None:
    """One-line text of a node with no sub-parts (None when it needs a list)."""
    if p.children:
        return None
    return prose_text(p, linker)


def _branch(p: Prose, linker: Linker | None, words: tuple[str, ...]) -> tuple[str | None, list[Prose], str | None]:
    """(inline text, sub-parts, role of the list) for an if/then/else branch."""
    text = _strip_word(p.text, words)
    if p.children and (not text or _HEADER_ONLY.match(p.text) or p.role in ("all", "any", "then", "else")):
        kids = p.children
        if len(kids) == 1 and not kids[0].children:
            return prose_text(kids[0], linker), [], None
        role = p.role if p.role in ("all", "any") else (kids[0].role if len(kids) == 1 else "all")
        if len(kids) == 1 and kids[0].role in ("all", "any"):
            kids = kids[0].children
        return None, kids, role if role in ("all", "any") else "all"
    stripped = Prose(text=text, children=p.children, tla=p.tla, loc=p.loc, fallback=p.fallback, role=None)
    if not p.children:
        return prose_text(stripped, linker), [], None
    return prose_text(stripped, linker), p.children, None


def _prose_lines(p: Prose, depth: int, linker: Linker | None) -> list[str]:
    pad = "  " * depth
    role = getattr(p, "role", None)
    lets = [c for c in p.children if getattr(c, "role", None) == "let"]
    if lets and role != "let":
        # a trailing "where: x means ..." (LET) belongs to the whole node, after its body
        body = Prose(text=p.text, children=[c for c in p.children if c not in lets], tla=p.tla, loc=p.loc,
                     fallback=p.fallback, role=role)
        out = _prose_lines(body, depth, linker)
        cont = pad + "  "
        for let in lets:
            out += ["", f"{cont}**where**"]
            for c in let.children:
                out += _prose_lines(c, depth + 1, linker)
        return out
    if role == "if" and len(p.children) >= 2:
        cond, cons = p.children[0], p.children[1]
        other = p.children[2] if len(p.children) > 2 else None
        if cond.role in ("all", "any") and cond.children:
            c_text, c_parts, c_role = None, cond.children, cond.role
        else:
            c_text, c_parts, c_role = _branch(cond, linker, ("if",))
        t_text, t_parts, t_role = _branch(cons, linker, ("then",))
        c_text, t_text = _lower_first(c_text), _lower_first(t_text)
        o_text, o_parts, o_role = _branch(other, linker, ("otherwise", "else")) if other is not None else (None, [], None)
        o_text = _lower_first(o_text)
        if not c_parts and not t_parts and not o_parts:
            line = f"{pad}- **If** {c_text} **then** {t_text}"
            if other is not None:
                line += f", **otherwise** {o_text}"
            return [line]
        cont = pad + "  "  # continuation paragraphs of this same list item
        out = [f"{pad}- **If** " + (c_text if c_text is not None else _LIST_HEAD.get(c_role or "all"))]
        for i, part in enumerate(c_parts):
            out += _part_lines(part, depth + 1, linker, _JOINER.get(c_role or "all") if i else None)
        out += ["", f"{cont}**then** " + (t_text if t_text is not None else _LIST_HEAD.get(t_role or "all"))]
        for i, part in enumerate(t_parts):
            out += _part_lines(part, depth + 1, linker, _JOINER.get(t_role or "all") if i else None)
        if other is not None:
            out += ["", f"{cont}**otherwise** " + (o_text if o_text is not None else _LIST_HEAD.get(o_role or "all"))]
            for i, part in enumerate(o_parts):
                out += _part_lines(part, depth + 1, linker, _JOINER.get(o_role or "all") if i else None)
        return out
    if role == "not":
        if p.children:
            inner = p.children[0] if len(p.children) == 1 else None
            if inner is not None and not inner.children:
                return [f"{pad}- It is **not** the case that {prose_text(inner, linker)}"]
            out = [f"{pad}- It is **not** the case that:"]
            for c in p.children:
                out += _prose_lines(c, depth + 1, linker)
            return out
        text = prose_text(p, linker)
        text = re.sub(r"^It is not (true|the case) that\s*", "It is **not** the case that ", text)
        return [f"{pad}- {text}"]
    if role == "else":  # OTHER arm of a CASE
        text = _strip_word(p.text, ("otherwise", "else"))
        if not p.children:
            return [f"{pad}- **Otherwise** {text}".rstrip()]
        out = [f"{pad}- **Otherwise**" + (f" {text}" if text else "")]
        for c in p.children:
            out += _prose_lines(c, depth + 1, linker)
        return out
    out = [f"{pad}- {prose_text(p, linker)}"]
    for c in p.children:
        out += _prose_lines(c, depth + 1, linker)
    return out


def strip_markup(text: str) -> str:
    """Plain text without markup braces (for Mermaid labels, titles)."""
    return _MARKUP.sub(lambda m: m.group(3) if m.group(1) else (m.group(5) if m.group(4) else m.group(6)), text)


# ---------------------------------------------------------------------------
# Trace narration
# ---------------------------------------------------------------------------

_MAX_PARTS = 3  # list changed keys individually up to this many


def _pairs(v: dict) -> dict[str, dict] | None:
    """Key text -> value for functions / records (None for other values)."""
    if not isinstance(v, dict):
        return None
    if v.get("t") == "fn":
        return {friendly_value(k): x for k, x in v.get("v", [])}
    if v.get("t") == "record":
        return {f".{k}": x for k, x in v.get("v", [])}
    return None


def _change_phrases(var: str, old: dict | None, new: dict | None) -> list[str]:
    """Plain-markup phrases describing how ``var`` changed (only the parts that changed)."""
    if new is None:
        return [f"{{{{var:{var}}}}} disappears"]
    if old is not None:
        po, pn = _pairs(old), _pairs(new)
        if po is not None and pn is not None and set(po) == set(pn):
            diff = [k for k in pn if po[k] != pn[k]]
            if 0 < len(diff) <= _MAX_PARTS:
                out = []
                for k in diff:
                    part = k if k.startswith(".") else f"[{k}]"
                    out.append(f"{{{{var:{var}}}}}`{part}` becomes `{friendly_value(pn[k])}`")
                return out
    return [f"{{{{var:{var}}}}} becomes `{friendly_value(new)}`"]


def narrate_trace(spec: SpecIR, result: TLCResult) -> list[Prose]:
    """A behavior as a numbered story: the start state, then for each step the
    action and only what changed.  Loops (lasso) and stuttering are explained."""
    story: list[Prose] = []
    states = [s for s in result.trace if s.kind == "state"]
    prev: dict | None = None
    step = 0
    for s in states:
        step += 1
        if prev is None:
            parts = [f"{{{{var:{k}}}}} is `{friendly_value(v)}`" for k, v in sorted(s.values.items())]
            if len(parts) <= _MAX_PARTS:
                story.append(Prose(text="Start: " + ", ".join(parts) + "."))
            else:
                story.append(Prose(text="Start:", children=[Prose(text=p) for p in parts]))
        else:
            changed = sorted(k for k in set(s.values) | set(prev) if s.values.get(k) != prev.get(k))
            phrases = [ph for k in changed for ph in _change_phrases(k, prev.get(k), s.values.get(k))]
            what = f"{{{{action:{s.action}}}}} happens" if s.action else "A step happens"
            if not phrases:
                story.append(Prose(text=f"{what}, but nothing changes."))
            elif len(phrases) <= _MAX_PARTS:
                story.append(Prose(text=f"{what}: " + ", ".join(phrases) + "."))
            else:
                story.append(Prose(text=f"{what}:", children=[Prose(text=p) for p in phrases]))
        prev = s.values
    for s in result.trace:
        if s.kind == "stuttering":
            story.append(Prose(text="From here on nothing happens any more: the system stays in this state forever."))
        elif s.kind == "back_to_state" and s.back_to is not None:
            story.append(Prose(text=f"From here the system goes back to the situation of step {s.back_to} "
                                    "and repeats the same steps forever."))
    return story


# ---------------------------------------------------------------------------
# Optional collaborators (graceful degradation while they are missing)
# ---------------------------------------------------------------------------


def _english():
    try:
        from tlaviz import english
    except Exception:  # pragma: no cover - module missing/broken
        return None
    return english


def _call(fn_name: str, *args, default=None):
    mod = _english()
    fn = getattr(mod, fn_name, None) if mod else None
    if fn is None:
        return default
    try:
        return fn(*args)
    except Exception:  # never let an explanation bug hide the rest of the guide
        return default


def _basename_of(path: str) -> str:
    return path.replace("\\", "/").rsplit("/", 1)[-1]


_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def _static_refinements(spec: SpecIR) -> list:
    try:
        from tlaviz import refinement
    except Exception:  # pragma: no cover
        return []
    root = spec.root_module
    spec_dir = None
    if root is not None and root.path:
        import os

        spec_dir = os.path.dirname(root.path)
    try:
        return list(refinement.refinements(spec, spec_dir=spec_dir) or [])
    except Exception:
        return []


def _design_module():
    try:
        from tlaviz import design
    except Exception:  # pragma: no cover - module missing/broken
        return None
    return design


def _proofs_module():
    try:
        from tlaviz import proofs
    except Exception:  # pragma: no cover - module missing/broken
        return None
    return proofs


def _static_proofs(spec: SpecIR) -> list:
    """Proof reports found without running anything (``tlaviz.proofs``), [] if unavailable."""
    mod = _proofs_module()
    if mod is None:
        return []
    root = spec.root_module
    try:
        if root is not None and root.path and hasattr(mod, "proofs_for"):
            res = mod.proofs_for(root.path, spec)[0]  # also finds separate proof modules (e.g. XProof.tla)
        elif hasattr(mod, "analyze_proofs"):
            res = mod.analyze_proofs(spec)
        else:
            return []
    except Exception:
        return []
    if res is None:
        return []
    return list(res) if isinstance(res, (list, tuple)) else [res]


def _static_findings(spec: SpecIR) -> list[Finding]:
    try:
        from tlaviz.review_static import static_findings
    except Exception:  # pragma: no cover
        return []
    try:
        return static_findings(spec)
    except Exception:  # pragma: no cover
        return []


# ---------------------------------------------------------------------------
# Rendering
# ---------------------------------------------------------------------------

_SEVERITY_ORDER = {"error": 0, "warning": 1, "info": 2, "ok": 3}
_SEVERITY_ICON = {"error": "❌", "warning": "⚠️", "info": "ℹ️", "ok": "✅"}


def _slug(text: str) -> str:
    return re.sub(r"[^A-Za-z0-9_-]+", "-", text).strip("-")


def _plural(n: int, word: str, plural: str | None = None) -> str:
    return f"{n} {word if n == 1 else (plural or word + 's')}"


def _from_doc(summary: str, d) -> bool:
    """True when an ActionSummary.summary is just the author's (unverified) comment."""
    if d is None or not d.doc:
        return False
    first = " ".join(strip_markup(summary).split()).rstrip(".")
    return bool(first) and " ".join(d.doc.split()).startswith(first)


class _LinkerProxy:
    """The guide's linker (callable) that can also append a step summary after a link."""

    def __init__(self, guide: _Guide) -> None:
        self.guide = guide

    def __call__(self, kind: str, name: str) -> str | None:
        return self.guide._linker_impl(kind, name)

    def suffix(self, kind: str, name: str) -> str:
        return self.guide._summary_suffix(kind, name)


class _PlainLinker:
    """Links without summaries (used inside summaries, so they never nest)."""

    def __init__(self, guide: _Guide) -> None:
        self.guide = guide

    def __call__(self, kind: str, name: str) -> str | None:
        return self.guide._linker_impl(kind, name)


class _Guide:
    def __init__(self, spec: SpecIR, report: ReviewReport | None, reference_link: str | None) -> None:
        self.spec = spec
        self.report = report
        self.reference_link = reference_link
        self.defs: dict[str, Definition] = {}
        for mod in mermaid._module_order(spec):
            for d in spec.modules[mod].definitions:
                self.defs.setdefault(d.name, d)
        self.variables = mermaid._variable_names(spec)
        model = spec.model
        self.cfg_invariants = list(model.invariants) if model else []
        self.cfg_properties = list(model.properties) if model else []
        self.actions = [d for d in mermaid.action_definitions(spec, kinds=[ROLE_ACTION])]
        self.action_names = {d.name for d in self.actions}
        inv_names = list(self.cfg_invariants)
        for d in self.defs.values():
            if (ROLE_INVARIANT in d.roles or ROLE_TYPE_INVARIANT in d.roles) and d.name not in inv_names:
                inv_names.append(d.name)
        inv_names = [n for n in inv_names if n in self.defs]
        self.type_invariants = [n for n in inv_names if ROLE_TYPE_INVARIANT in self.defs[n].roles]
        self.invariants = [n for n in inv_names if n not in self.type_invariants]
        prop_names = [n for n in self.cfg_properties if n in self.defs]
        for d in self.defs.values():
            if ROLE_PROPERTY in d.roles and d.name not in prop_names:
                prop_names.append(d.name)
        self.properties = prop_names
        self.findings = review_findings(spec, report)
        self.summaries: dict[str, ActionSummary] = _call("action_summaries", spec, default={}) or {}
        self.var_summaries: dict[str, VariableSummary] = _call("variable_summaries", spec, default={}) or {}
        self.anchors: set[str] = set()
        self.mv_ctx = model_value_sets(spec)
        self.glossary: list[str] = []
        self.linker = _LinkerProxy(self)
        self._annotate = False
        self._mentioned: set[str] = set()
        self._own_card: str | None = None
        self.prefix = ""  # anchor prefix, e.g. "abs-" for the simple spec of a refinement
        self._proofs: list | None = None
        self._fairness: list[Prose] | None = None
        self._design = None
        self._tour: TLCResult | None = None
        self._lifecycles: list = []
        self._refinements: list | None = None
        self._init_states: list | None = None
        self._guarantees = None  # GuaranteeReport, False when unavailable
        self._all_reports: dict | None = None  # cfg -> ReviewReport for every model (--all-models)
        self._abstract: dict[str, object] = {}
        for n in self.invariants + self.type_invariants + self.properties:
            self.anchors.add(f"def-{n}")
        for d in self.actions:
            self.anchors.add(f"def-{d.name}")
        for v in self.variables:
            self.anchors.add(f"var-{v}")

    # -- links ----------------------------------------------------------------
    def _linker_impl(self, kind: str, name: str) -> str | None:
        anchor = self._link(kind, name)
        return None if anchor is None else self.prefix + anchor

    # -- step summaries ("Freeze (the source stops taking writes: phase becomes ...)") --------
    @contextlib.contextmanager
    def annotating(self):
        """Within this block, the first mention of a step per section gets its one-line summary."""
        old = self._annotate
        self._annotate = True
        try:
            yield
        finally:
            self._annotate = old

    @contextlib.contextmanager
    def quiet(self):
        """Within this block step mentions get no summaries (lists of many steps)."""
        old = self._annotate
        self._annotate = False
        try:
            yield
        finally:
            self._annotate = old

    def step_summary(self, name: str) -> str:
        """One-line summary of a step, built only from its analyzed When/Then (never from the
        author's comment, which is unverified): "if <condition>: <effect>; <effect>"."""
        s = self.summaries.get(name)
        if s is None:
            return ""
        plain = _PlainLinker(self)
        effects = [markup_to_markdown(e.prose.text, plain) for e in s.then[:2]]
        if len(s.then) > 2:
            effects.append(f"and {len(s.then) - 2} more change{'s' if len(s.then) > 3 else ''}")
        if not effects:
            effects = [markup_to_markdown(p.text, plain) for p in s.other[:1]]
        if not effects and s.summary is not None and not _from_doc(s.summary.text, self.defs.get(name)):
            effects = [markup_to_markdown(s.summary.text, plain).rstrip(". ")]
        if not effects:
            return ""
        text = "; ".join(effects)
        if len(s.when) == 1 and not s.when[0].children:
            cond = markup_to_markdown(s.when[0].text, plain)
            text = f"if {cond[:1].lower() + cond[1:] if cond[1:2].islower() else cond}: {text}"
        return text

    def _summary_suffix(self, kind: str, name: str) -> str:
        if not self._annotate or kind not in ("action", "def") or name not in self.action_names:
            return ""
        if name in self._mentioned or name == self._own_card:
            return ""
        self._mentioned.add(name)
        text = self.step_summary(name)
        return f" ({text})" if text else ""

    def _link(self, kind: str, name: str) -> str | None:
        anchor = _default_linker(kind, name)
        if anchor in self.anchors:
            return anchor
        if kind in ("def", "action") and name in self.defs and ROLE_VARS_TUPLE not in self.defs[name].roles:
            # A definition from any user module (including EXTENDed ones) without its own card:
            # it gets an entry in "Terms used in this model".
            if name not in self.glossary:
                self.glossary.append(name)
            return anchor
        return None

    def md(self, text: str) -> str:
        return markup_to_markdown(text, self.linker)

    def prose(self, p: Prose, depth: int = 0) -> str:
        return prose_to_markdown(p, depth=depth, linker=self.linker)

    def name_link(self, kind: str, name: str) -> str:
        return self.md(f"{{{{{kind}:{name}}}}}")

    def finding_anchor(self, f: Finding) -> str:
        return "finding-" + _slug(f.id)

    def findings_for(self, name: str) -> list[Finding]:
        return [f for f in self.findings if name in f.subjects and f.severity != "ok"]

    def author_note(self, doc: str | None) -> list[str]:
        """The spec's own comment, clearly labelled as unverified (it may be AI-written and wrong)."""
        if not doc:
            return []
        # Keep the comment's own paragraphs and list items (same rules as the technical docs).
        lines = doc_markdown_lines(doc, self.md)
        head = "> 💬 *Comment in the spec (written by its author, not verified):*"
        if lines and not lines[0].startswith(("- ", "1.")) and not re.match(r"^\d+\. ", lines[0]):
            out = [head + " " + lines[0]]
            rest = lines[1:]
        else:
            out = [head, ">"]
            rest = lines
        out += [("> " + line) if line else ">" for line in rest]
        return out + [""]

    def helper_terms(self, d: Definition) -> list[str]:
        """Links to the "Terms used" entries of the definitions this one refers to directly."""
        names = [c for c in sorted(set(d.calls)) if c in self.defs and c != d.name
                 and ROLE_VARS_TUPLE not in self.defs[c].roles]
        if not names:
            return []
        return ["**Terms used:** " + ", ".join(self.name_link("def", c) for c in names), ""]

    def glossary_section(self, *, heading: str = "## <a id=\"terms\"></a>Terms used in this model",
                         entry_level: str = "###") -> list[str]:
        """Plain-English meaning of every referenced definition without its own card (from any user module)."""
        out: list[str] = []
        i = 0
        while i < len(self.glossary):  # entries may reference further definitions
            name = self.glossary[i]
            i += 1
            h = self.defs[name]
            out += [f'{entry_level} <a id="{self.prefix}def-{name}"></a>What {code(mermaid._signature(h))} means', ""]
            module = next((m for m in mermaid._module_order(self.spec)
                           if any(x.name == name for x in self.spec.modules[m].definitions)), None)
            if module and module != self.spec.root:
                out += [f"*Defined in module {code(module)}.*", ""]
            out += self.author_note(h.doc)
            expl = self.explanation(name)
            out += [self.prose(expl) if expl is not None else "*No plain-English explanation is available.*", ""]
            out += self.helper_terms(h)
            out += self.show_tla(h.source)
        if not out:
            return []
        return ([heading, "", "Helper definitions that the rules and actions above refer to.", ""] + out)

    def show_tla(self, source: str, label: str = "Show TLA+") -> list[str]:
        if not source:
            return []
        return [f"<details><summary>{label}</summary>", "", fence(source), "", "</details>", ""]


    # -- card titles ---------------------------------------------------------------------
    UNVERIFIED = " *(author's description, unverified)*"

    @staticmethod
    def first_sentence(doc: str) -> str:
        blocks = doc_markdown_lines(doc, lambda t: t)
        text = blocks[0] if blocks else ""
        if re.match(r"^(-|\d+\.) ", text):  # the comment starts with a list: no title sentence
            return ""
        text = " ".join(text.split())
        m = re.match(r"^(.+?[.!?])(\s|$)", text)
        return (m.group(1) if m else text).rstrip(".")

    @staticmethod
    def name_words(name: str) -> str:
        words = re.sub(r"(?<=[a-z0-9])(?=[A-Z])|_", " ", name).split()
        if not words:
            return name
        text = " ".join([words[0]] + [w.lower() if not w.isupper() else w for w in words[1:]])
        return text[:1].upper() + text[1:]

    def rule_headline(self, name: str) -> str | None:
        h = _call("rule_headline", self.spec, name)
        if h is None:
            return None
        raw = h.text if isinstance(h, Prose) else str(h)
        if re.sub(r"[^a-z0-9]", "", strip_markup(raw).lower()) == re.sub(r"[^a-z0-9]", "", name.lower()):
            return None  # just the name in words: says nothing about what the formula checks
        if isinstance(h, Prose):
            return self.ptext(h)
        return self.md(str(h))

    def author_title(self, d: Definition | None) -> str | None:
        """The author's description (first sentence of the comment) or None, via english.doc_title."""
        if d is None or not d.doc:
            return None
        if not self.first_sentence(d.doc):
            return None  # the comment starts with a list: no one-line description
        mod = _english()
        fn = getattr(mod, "doc_title", None) if mod else None
        if fn is not None:
            try:
                title = fn(d)
            except Exception:  # pragma: no cover
                return None
            own = self.first_sentence(d.doc)
            if title and own and len(" ".join(title.split())) > len(own) + 1 and \
                    any(re.match(r"^(-|\d+\.) ", b) for b in doc_markdown_lines(d.doc, lambda t: t)):
                return own  # never run a list's items into the title
            return title
        return self.first_sentence(d.doc)

    def checks_text(self, name: str) -> str | None:
        """One line saying what the formula actually checks (generated, never the comment)."""
        headline = self.rule_headline(name)
        if headline is None:
            expl = self.explanation(name)
            if expl is not None and not expl.children and getattr(expl, "role", None) != "if":
                headline = self.ptext(expl)
        return headline

    def card_lines(self, d: Definition | None, checks: str | None, *, label: str = "checks") -> list[str]:
        """Author's description line (labelled unverified) + "What the formula actually ..." line."""
        out: list[str] = []
        title = self.author_title(d)
        if title:
            out += [self.md(title) + self.UNVERIFIED, ""]
        if checks:
            out += [f"**What the formula actually {label}:** {checks}", ""]
        return out

    def rest_of_doc(self, d: Definition | None) -> list[str]:
        """The author's full comment when it says more than the description line."""
        if d is None or not d.doc:
            return []
        title = " ".join((self.author_title(d) or "").split()).rstrip(".")
        blocks = [b for b in doc_markdown_lines(d.doc, lambda t: t) if b]
        if len(blocks) > 1 or " ".join(blocks[0].split()).rstrip(".") != title if blocks else False:
            return self.author_note(d.doc)
        return []

    _SHORT_STATUS = [("❌", "❌ Broken"), ("✅", "✅ Checked"), ("⏳", "⏳ Not checked yet"),
                     ("⚠️ **Never", "⚪ Never checked"), ("⚠️ **Not broken", "🟡 Not broken before the check stopped"),
                     ("⚠️", "⚠️ Unknown"), ("❔", "❔ Unknown")]

    def short_status(self, status: str) -> str:
        for prefix, short in self._SHORT_STATUS:
            if status.startswith(prefix):
                return short
        return ""

    # -- values -----------------------------------------------------------------
    def type_of(self, var: str, value) -> str:
        """Declared type (from the type invariant) or, failing that, the type inferred from a value."""
        vs = self.var_summaries.get(var)
        tag = getattr(vs, "type_tag", None) if vs is not None else None
        if tag:
            return code(tag)
        if value is None:
            return ""
        return code(friendly_type(value, ctx=self.mv_ctx)) + " *(inferred)*"

    def value_table(self, values: dict) -> list[str]:
        rows = [[self.name_link("var", k), self.type_of(k, v), code(friendly_value(v))] for k, v in sorted(values.items())]
        return table(["Variable", "Type", "Value"], rows) + [""]

    def before_after_table(self, before: dict, after: dict, *, changed_only: bool = True) -> list[str]:
        rows = []
        for k in sorted(set(before) | set(after)):
            changed = before.get(k) != after.get(k)
            if changed_only and not changed:
                continue
            b = code(friendly_value(before[k])) if k in before else "—"
            a = code(friendly_value(after[k])) if k in after else "—"
            if changed and not changed_only:
                a = f"**{a}** ✱"
            rows.append([self.name_link("var", k), self.type_of(k, after.get(k, before.get(k))), b, a])
        return table(["Variable", "Type", "Before", "After"], rows) + [""]

    def state_tables(self, result: TLCResult) -> list[str]:
        """The run as tables: the full start state, then before/after of what each step changed."""
        states = [s for s in result.trace if s.kind == "state"]
        if not states:
            return []
        out = ["<details><summary>The run as tables (start state, then what each step changed)</summary>", ""]
        out += ["**Step 1 — start**", ""] + self.value_table(states[0].values)
        for prev, cur in zip(states, states[1:]):
            act = self.name_link("action", cur.action) if cur.action else "a step"
            out += [f"**Step {cur.index} — {act}**", ""]
            if prev.values == cur.values:
                out += ["*Nothing changes.*", ""]
            else:
                out += self.before_after_table(prev.values, cur.values)
        last = states[-1]
        out += [f"**Full state at the end (step {last.index})**", ""] + self.value_table(last.values)
        return out + ["</details>", ""]

    def legend(self) -> list[str]:
        return [f"*How values are shown:* {VALUE_LEGEND}.", ""]

    # -- facts ----------------------------------------------------------------
    @property
    def tlc(self) -> TLCResult | None:
        return self.report.tlc if self.report else None

    def distinct_states(self) -> int | None:
        return self.tlc.stats.distinct if self.tlc else None

    def explanation(self, name: str) -> Prose | None:
        return _call("explain_definition", self.spec, name)

    def modifiers_of(self, variables: Iterable[str]) -> list[str]:
        vs = set(variables)
        return [d.name for d in self.actions if vs & set(d.vars_primed)]

    # -- sections -------------------------------------------------------------
    def header(self, has_terms: bool = False) -> list[str]:
        spec = self.spec
        out = [f"# Reviewer's guide: {code(spec.root)}", ""] + self.setup_header()
        out += ["This guide explains, in plain English, what this model describes and which rules it promises. "
                "It is generated mechanically from the specification (no AI): every sentence comes from a fixed "
                "rule, and anything without a rule is shown as the original code. Click **Show TLA+** to see the "
                "exact source behind any card.", ""]
        root = spec.root_module
        if root and root.doc:
            out += ["> " + self.md(" ".join(root.doc.split())), ""]
        sections = []
        if self.guarantee_report() is not None:
            sections.append(("What is guaranteed", "guarantees"))
        sections += [("Verdict", "verdict"), ("Can you trust this result?", "trust")]
        if self.refinements():
            sections.append(("Behaves like a simpler spec", "refines"))
        if self.has_design_section():
            sections.append(("The design at a glance", "design"))
        sections += [("What this model describes", "describes"), ("What must always be true", "always")]
        if self.report is not None and self.report.mutations:
            sections.append(("Would the checks notice a bug?", "mutations"))
        sections += [("What can happen", "happen"), ("What must eventually happen", "eventually")]
        if any(r.theorems for r in self.proof_reports()):
            sections.append(("Proofs", "proofs"))
        if self.violation_trace():
            sections.append(("What went wrong", "wrong"))
        if len(self._setup_paths()) >= 2:
            sections.append(("The setups one by one", "setup-details"))
        sections += [("What this check does not cover", "limits"), ("All findings", "findings")]
        if has_terms:
            sections.append(("Terms used", "terms"))
        out += ["**Contents:** " + " · ".join(f"[{t}](#{a})" for t, a in sections), ""]
        return out

    def verdict(self) -> list[str]:
        out = ['## <a id="verdict"></a>Verdict', ""]
        errors = [f for f in self.findings if f.severity == "error"]
        warnings = [f for f in self.findings if f.severity == "warning"]
        tlc = self.tlc
        if errors:
            kind = "CAUTION"
            head = f"❌ **{_plural(len(errors), 'problem')} need{'s' if len(errors) == 1 else ''} your attention**"
            if warnings:
                head += f", plus {_plural(len(warnings), 'warning')}."
            else:
                head += "."
        elif warnings:
            kind = "WARNING"
            head = f"⚠️ **No hard failures, but {_plural(len(warnings), 'warning')} to review.**"
        elif tlc is not None and tlc.status == "ok":
            kind = "TIP"
            head = "✅ **No problems found.**"
        else:
            kind = "NOTE"
            head = "ℹ️ **No problems spotted by the quick checks.**"
        body = [head, ""]
        for f in errors + warnings:
            body.append(f"- {_SEVERITY_ICON[f.severity]} [{self.md(f.title)}](#{self.finding_anchor(f)})")
        if errors or warnings:
            body.append("")
        body.append(self.check_status_line())
        out += alert(kind, body) + [""]
        return out

    def check_status_line(self) -> str:
        tlc = self.tlc
        if self.spec.model is None and tlc is None:
            return ("⏳ **This model has NOT been checked.** It has no setup (a `.cfg` file with the "
                    "concrete sizes), so the model checker cannot run on it directly. Such specifications are "
                    "often checked through another module that fills in the sizes — review that one instead.")
        if self.report is None or tlc is None:
            return ("⏳ **This model has NOT been checked yet.** Nothing above or below says the rules actually "
                    "hold — only what they say. Run `tlaviz review` without `--static` to explore every "
                    "reachable state with the TLC model checker.")
        n = tlc.stats.distinct
        states = f"{n:,} distinct states" if n is not None else "the reachable states"
        if tlc.status == "ok":
            return (f"🔎 The model checker explored all {states} within the sizes of this setup "
                    "and found no broken rule.")
        if tlc.status in ("invariant_violated", "property_violated", "deadlock"):
            what = {"invariant_violated": f"rule {code(tlc.violated or '?')} is broken",
                    "property_violated": f"promise {code(tlc.violated or '?')} is broken",
                    "deadlock": "the system can get completely stuck"}[tlc.status]
            return (f"🔎 The model checker found that {what} after exploring {states}; "
                    "see [What went wrong](#wrong). It stops at the first failure, so other rules were only "
                    "checked in the states explored before that.")
        return (f"⚠️ The model checker did not finish normally ({_plain(tlc.status)}): "
                + _plain(" ".join(tlc.summary.split()).rstrip(".") or "see the findings")
                + ". Treat every ✅ below as unproven.")

    def describes(self) -> list[str]:
        out = ['## <a id="describes"></a>What this model describes', ""]
        scope = self.report.scope if self.report and self.report.scope else (_call("model_scope", self.spec, default=[]) or [])
        out += ['### <a id="things"></a>The things in the system', ""]
        if scope:
            out += ["The model is checked with these concrete sizes and values:", ""]
            out += [self.prose(p) for p in scope] + [""]
        elif self.spec.model and self.spec.model.constants:
            out += ["The model is checked with these concrete values:", ""]
            out += [f"- {code(k)} = {code(v)}" for k, v in sorted(self.spec.model.constants.items())] + [""]
        elif self.spec.model is not None:
            out += ["The model has no size parameters to configure: everything it describes is fixed in the "
                    "specification itself.", ""]
        else:
            out += ["*No setup (`.cfg` file) was found, so the sizes of the system are not fixed and the model "
                    "cannot be checked as is.*", ""]
        out += self.variables_section()
        diagram = mermaid.action_variable_graph(self.spec)
        if diagram:
            out += ['### <a id="interactions"></a>How the pieces interact', ""]
            reads = " -.- " in diagram
            out += ["Rounded boxes are the things that can happen (actions); cylinders are the data the system "
                    "keeps. A solid arrow means the action can **change** that data"
                    + ("; a thin grey line means it only **reads** it." if reads else ".")
                    + " An action with no arrow to some data leaves it alone.", ""]
            out += [fence(diagram, "mermaid"), ""]
        for sm in self.spec.state_machines:
            out += [f'### Stages of {code(sm.variable)}', ""]
            per = " (separately for each process)" if sm.indexed else ""
            out += [f"{code(sm.variable)} records which stage the system is in{per}. "
                    "Arrows show which action moves it from one stage to the next.", ""]
            if not sm.complete:
                out += alert("WARNING", ["This picture may be missing some moves: some actions change "
                                         f"{code(sm.variable)} in a way the tool could not follow."]) + [""]
            out += [fence(mermaid.state_machine(sm), "mermaid"), ""]
        return out

    def variables_section(self) -> list[str]:
        if not self.variables:
            return []
        out = ['### <a id="state"></a>What the system keeps track of', ""]
        out += [f"The model's state consists of {_plural(len(self.variables), 'variable')}. "
                "Every step of the system changes some of them.", ""]
        out += self.legend()
        compact = len(self.variables) > 8
        table_rows: list[list[str]] = []
        for v in self.variables:
            vs = self.var_summaries.get(v)
            if not compact:
                out.append(f'#### <a id="{self.prefix}var-{v}"></a>{code(v)}')
                out.append("")
            rows = []
            if vs and vs.doc:
                rows.append(("Meaning", self.md(vs.doc)))
            tag = getattr(vs, "type_tag", None) if vs is not None else None
            if tag:
                rows.append(("Type", code(tag)))
            if vs and vs.type_prose:
                rows.append(("Kind of value", prose_text(vs.type_prose, self.linker)))
            if vs and vs.initial:
                init = prose_text(vs.initial, self.linker)
                if init.lower().startswith("starts as "):
                    init = init[len("starts as "):]
                rows.append(("Starts as", init))
            modified = vs.modified_by if vs else self.modifiers_of([v])
            modified = [a for a in modified if a in self.action_names] or modified
            rows.append(("Changed by", ", ".join(self.name_link("action", a) for a in modified)
                         if modified else "⚠️ *no action changes it — it keeps its initial value forever*"))
            if vs is not None:
                cons = [c for c in vs.constrained_by if c in self.invariants]
                rows.append(("Checked by", ", ".join(self.name_link("def", c) for c in cons) if cons
                             else "⚠️ *no rule (other than its data shape) checks this value*"))
            if compact:
                info = dict(rows)
                table_rows.append([f'<a id="{self.prefix}var-{v}"></a>{code(v)}', info.get("Type", ""),
                                   "<br>".join(x for x in (info.get("Meaning", ""), info.get("Kind of value", "")) if x),
                                   info.get("Starts as", ""), info["Changed by"], info.get("Checked by", "")])
            else:
                out += [f"- **{k}:** {val}" for k, val in rows] + [""]
        if compact:
            out += table(["Data", "Type", "What it holds", "Starts as", "Changed by", "Checked by"], table_rows) + [""]
        return out

    # -- invariants ------------------------------------------------------------
    def invariant_status(self, name: str) -> str:
        if name not in self.cfg_invariants:
            return "⚠️ **Never checked** — it is not listed in this setup, so the model checker ignores it"
        tlc = self.tlc
        if tlc is None:
            return "⏳ **Not checked yet** — the model checker has not been run"
        if tlc.status == "invariant_violated" and tlc.violated == name:
            return "❌ **Broken** — see [What went wrong](#wrong)"
        n = tlc.stats.distinct
        if tlc.status == "ok":
            return f"✅ **Held in all {n:,} reachable states**" if n is not None else "✅ **Held in every reachable state**"
        if tlc.status in ("invariant_violated", "property_violated", "deadlock"):
            return ("⚠️ **Not broken before the check stopped** at another failure"
                    + (f" ({n:,} states explored)" if n is not None else ""))
        return "⚠️ **Unknown** — the model check did not finish"

    def vacuity_for(self, name: str) -> list[VacuityResult]:
        return [v for v in (self.report.vacuity if self.report else []) if v.invariant == name]

    def invariant_card(self, name: str, *, small: bool = False) -> list[str]:
        d = self.defs[name]
        level = "####" if small else "###"
        status = self.invariant_status(name)
        kind = "data shape" if small else "always true"
        out = [f'{level} <a id="{self.prefix}def-{name}"></a>🛡️ {code(name)} · {kind} — {self.short_status(status)}', ""]
        out += self.card_lines(d, self.checks_text(name))
        out += [status, ""]
        expl = self.explanation(name)
        out += self.rest_of_doc(d)
        if expl is not None:
            out += ["**In plain English:**", "", self.prose(expl), ""]
        else:
            out += ["*No plain-English explanation is available; see the TLA+ below.*", ""]
        out += self.helper_terms(d)
        vacs = self.vacuity_for(name)
        for vac in vacs:
            ante = code(" ".join(vac.antecedent_tla.split()))
            if vac.reachable is False:
                out += alert("WARNING", [
                    f"**Possibly meaningless:** this rule only says something when {ante} is true, but that "
                    "is never the case in any checked state. The rule passes without ever being tested."
                    + (f" {_plain(vac.note)}" if vac.note else "")]) + [""]
            elif vac.reachable is True:
                freq = ""
                if vac.states_true is not None and vac.states_total:
                    freq = (f" It applies in {vac.states_true:,} of {vac.states_total:,} reachable states"
                            + (" — rarely, so this part is only lightly tested." if vac.states_true * 100 < vac.states_total
                               else "."))
                line = f"✅ The condition {ante} does happen, so this part of the rule is really tested.{freq}"
                out += [line, ""]
                if vac.witness:
                    out += ["<details><summary>Example: how that situation arises</summary>", ""]
                    out += [self._numbered(narrate_trace(self.spec, TLCResult(status="ok", trace=vac.witness)))]
                    out += ["", "</details>", ""]
            else:
                out += [f"❔ Could not determine whether {ante} ever happens."
                        + (f" {_plain(vac.note)}" if vac.note else ""), ""]
        breakers = self.modifiers_of(d.vars_read)
        if d.vars_read:
            out += ["**Data it looks at:** " + ", ".join(self.name_link("var", v) for v in d.vars_read), ""]
            out += ["**Actions that could break it** (they change that data): "
                    + (", ".join(self.name_link("action", a) for a in breakers) if breakers else "*none*"), ""]
        for f in self.findings_for(name):
            out += [f"{_SEVERITY_ICON.get(f.severity, '')} [{self.md(f.title)}](#{self.finding_anchor(f)})", ""]
        out += self.show_tla(d.source)
        return out

    def always(self) -> list[str]:
        out = ['## <a id="always"></a>What must always be true', ""]
        out += ["These are the safety rules (*invariants*): conditions that must hold in **every** state the "
                "system can reach. The model checker tries every possible order of events within the sizes of this "
                "setup and checks each rule in each state.", ""]
        if not self.invariants and not self.type_invariants:
            out += alert("WARNING", ["**This model states no rules at all.** Nothing is being checked about the "
                                     "system's behavior except that it does not crash."]) + [""]
            return out
        if not self.invariants:
            out += alert("WARNING", ["Only data-shape rules exist. Nothing checks that the system behaves "
                                     "*correctly* — only that values have the expected form."]) + [""]
        for n in self.invariants:
            out += self.invariant_card(n)
        if self.type_invariants:
            out += ['### <a id="data-shapes"></a>Data shapes', ""]
            out += ["These rules only check that every value has the expected form (for example "
                    "\"a number between 0 and 5\"). They catch modelling slips, not design bugs.", ""]
            for n in self.type_invariants:
                out += self.invariant_card(n, small=True)
        return out

    # -- actions ----------------------------------------------------------------
    def coverage_chip(self, name: str) -> str:
        cov = self.report.action_coverage if self.report else {}
        if self.report is None or not cov:
            return ""
        n = cov.get(name)
        if n is None:
            return "❔ *how often it happens is unknown*"
        if n == 0:
            return ("⚠️ **Never taken** while exploring every reachable state — either it is impossible or the "
                    "model is too small")
        return f"🔁 Happens — taken {n:,} time{'s' if n != 1 else ''} while exploring every reachable state"

    def action_card(self, d: Definition) -> list[str]:
        self._own_card = d.name
        try:
            return self._action_card(d)
        finally:
            self._own_card = None

    def _action_card(self, d: Definition) -> list[str]:
        s = self.summaries.get(d.name)
        sig = code(mermaid._signature(d))
        out = [f'### <a id="{self.prefix}def-{d.name}"></a>⚡ {sig} · step', ""]
        out += self.card_lines(d, self.step_summary(d.name) or None, label="does")
        chip = self.coverage_chip(d.name)
        if chip:
            out += [chip, ""]
        out += self.rest_of_doc(d)
        if s is None:
            changes = ", ".join(self.name_link("var", v) for v in d.vars_primed) or "*nothing*"
            out += [f"**Changes:** {changes}", ""]
        else:
            if s.quantifiers:
                quant = "; ".join(prose_text(q, self.linker) for q in s.quantifiers)
                out += [quant[:1].upper() + quant[1:] + ":", ""]
            out += ["**When:**", ""]
            out += [self.prose(p) for p in s.when] if s.when else ["- it is always possible"]
            out += ["", "**Then:**", ""]
            then = [self.prose(e.prose) for e in s.then] + [self.prose(p) for p in s.other]
            out += then if then else ["- *(no effect could be identified)*"]
            out += [""]
            mentioned = {e.variable for e in s.then} | set(s.unchanged) | set(d.vars_primed)
            loose = [v for v in self.variables if v not in mentioned]
            if not loose:
                out += ["Nothing else changes.", ""]
            else:
                out += ["Not mentioned by this action (their values are fixed by the definition that uses it, "
                        "or are otherwise unconstrained — check the TLA+): "
                        + ", ".join(self.name_link("var", v) for v in loose), ""]
        if d.uncertain or (s is not None and s.uncertain):
            out += alert("WARNING", ["The tool could not fully work out what this action changes; read its TLA+."]) + [""]
        for f in self.findings_for(d.name):
            out += [f"{_SEVERITY_ICON.get(f.severity, '')} [{self.md(f.title)}](#{self.finding_anchor(f)})", ""]
        out += self.helper_terms(d)
        out += self.show_tla(d.source)
        return out

    def happen(self) -> list[str]:
        out = ['## <a id="happen"></a>What can happen', ""]
        if not self.actions:
            out += ["*The tool could not identify the individual actions of this model.*", ""]
            return out
        out += [f"The system moves in steps. In each step exactly **one** of these "
                f"{_plural(len(self.actions), 'action')} happens; *When* lists what must be true for it to be "
                "possible, *Then* what it changes.", ""]
        if self.report and self.report.action_coverage:
            never = [d.name for d in self.actions if self.report.action_coverage.get(d.name) == 0]
            if never:
                out += alert("WARNING", ["These actions were **never taken** while exploring every reachable "
                                         "state: " + ", ".join(self.name_link("action", a) for a in never)
                                         + ". Steps that never run are never checked."]) + [""]
        for d in self.actions:
            out += self.action_card(d)
        return out


    # -- trust checklist ---------------------------------------------------------
    def trust_questions(self) -> list[TrustQuestion]:
        if self.report is not None and self.report.trust:
            qs = list(self.report.trust)
        else:
            qs = self.static_trust()
        if self.refinements() and not any(q.id == "refinement" for q in qs):
            qs.append(self.refinement_trust())
        return qs

    def static_trust(self) -> list[TrustQuestion]:
        """What can be answered without running anything; everything else is 'not checked yet'."""
        qs: list[TrustQuestion] = []
        model = self.spec.model
        if model is None:
            claim = ("Nothing can have been model-checked directly: there is no setup (`.cfg` file). "
                     "A claim that \"all invariants hold\" needs a concrete setup to mean anything.")
            qs.append(TrustQuestion("claim", "What exactly was claimed, and by which tool?", "warning", claim))
        else:
            claim = ("A model-checker (TLC) pass would only cover the sizes of this setup — not every possible size. "
                     "Nothing has been run yet, so any \"all invariants hold\" claim is unverified.")
            qs.append(TrustQuestion("claim", "What exactly was claimed, and by which tool?", "unknown", claim))
        qs.append(TrustQuestion("finished", "Did the check actually finish?", "unknown",
                                "Not checked yet — run `tlaviz review` without `--static`."))
        qs.append(TrustQuestion("vacuity", "Could the checks pass for a silly reason?", "unknown",
                                "Not checked yet: whether every action is ever taken and whether the rules' "
                                "\"if\" parts ever apply needs a model-checker run."))
        inv_findings = [f for f in self.findings if f.category == "invariants" and f.severity in ("error", "warning")]
        qs.append(TrustQuestion(
            "meaning", "Does each rule say what its name and comment claim?",
            "warning" if inv_findings else "info",
            "Read the plain-English statement of every rule and compare it with its name and comment "
            "(comments are written by the spec's author and are not verified).",
            [f.id for f in inv_findings]))
        theorems = [t for r in self.proof_reports() for t in r.theorems]
        multi = len({t.module for t in theorems}) > 1
        if not theorems:
            qs.append(TrustQuestion("proof", "If a proof is claimed, does it have escape hatches?", "info",
                                    "This specification contains no proofs; any guarantee comes from model checking only."))
        else:
            omitted = [t for t in theorems if t.omitted or not t.has_proof]
            qs.append(TrustQuestion(
                "proof", "If a proof is claimed, does it have escape hatches?", "warning" if omitted else "unknown",
                ("Some theorems are stated without a (complete) proof: "
                 + ", ".join(code(f"{t.module}.{t.name}" if multi else (t.name or t.kind)) for t in omitted)
                 + ". " if omitted else "")
                + "The proof checker (TLAPS) has not been run, so no proof is verified yet."))
        qs.append(TrustQuestion("model_vs_code", "Is this about the design or about the code?", "info",
                                "Everything here is about the design written in the model. Whether the real "
                                "implementation behaves like the model is a separate question that no model check answers."))
        if self.properties:
            fair = self.fairness()
            qs.append(TrustQuestion(
                "fairness", "Do the progress promises rely on reasonable fairness assumptions?",
                "info" if fair else "warning",
                "The model assumes: " + "; ".join(p.text.rstrip().rstrip(".") for p in fair) + "."
                if fair else "No fairness assumptions were found, so \"eventually\" promises can only hold trivially "
                             "or will fail."))
        else:
            qs.append(TrustQuestion("fairness", "Do the progress promises rely on reasonable fairness assumptions?",
                                    "info", "There are no progress promises, so fairness does not matter here."))
        return qs

    def trust_section(self) -> list[str]:
        qs = self.trust_questions()
        if not qs:
            return []
        icon = {"ok": "✅", "warning": "⚠️", "error": "❌", "unknown": "❔", "info": "ℹ️"}
        known = {f.id: f for f in self.findings}
        out = ['## <a id="trust"></a>Can you trust this result?', ""]
        out += ["Seven questions to ask before believing \"all invariants hold\" — answered from the evidence, "
                "not from anyone's say-so.", ""]
        rows = []
        for i, q in enumerate(qs, 1):
            answer = self.md(q.answer)
            links = [f"[{self.md(known[fid].title)}](#{self.finding_anchor(known[fid])})" for fid in q.finding_ids
                     if fid in known]
            section = self._trust_sections().get(q.id)
            if q.id == "refinement" and self.refinements():
                section = ("This model claims to behave like a simpler spec", "refines")
            if section:
                links.append(f"[{section[0]}](#{section[1]})")
            if links:
                answer += "<br>See: " + "; ".join(links)
            rows.append([str(i), f'<a id="trust-{_slug(q.id)}"></a>' + _plain(q.question),
                         icon.get(q.verdict, "❔"), answer])
        out += table(["#", "Question", "", "Answer"], rows, ["---:", ":---", ":---:", ":---"]) + [""]
        return out

    def _trust_sections(self) -> dict[str, tuple[str, str]]:
        out = {"claim": ("The things in the system", "things"), "meaning": ("What must always be true", "always"),
               "fairness": ("What must eventually happen", "eventually")}
        if self.report is not None and self.report.mutations:
            out["vacuity"] = ("Would the checks notice a bug?", "mutations")
        elif self.actions:
            out["vacuity"] = ("What can happen", "happen")
        if any(r.theorems for r in self.proof_reports()):
            out["proof"] = ("Proofs", "proofs")
        if self.violation_trace():
            out["finished"] = ("What went wrong", "wrong")
        return out

    # -- fairness ------------------------------------------------------------------
    def fairness(self) -> list[Prose]:
        if self._fairness is None:
            found = _call("fairness_assumptions", self.spec, default=None)
            if found is None:  # older layout: tlaviz.proofs
                mod = _proofs_module()
                fn = getattr(mod, "fairness_assumptions", None) if mod else None
                try:
                    found = fn(self.spec) if fn else []
                except Exception:  # pragma: no cover
                    found = []
            self._fairness = list(found or [])
        return self._fairness

    def fairness_block(self) -> list[str]:
        fair = self.fairness()
        if fair:
            out = ["**Fairness assumptions** — the model assumes these steps are not postponed forever "
                   "(progress promises rely on them; check they are realistic for your system):", ""]
            out += [self.prose(p) for p in fair] + [""]
            return out
        if self.properties:
            return alert("WARNING", ["**No fairness assumptions.** Without them the model allows the system to "
                                     "simply stop, so \"eventually\" promises cannot hold for a real reason."]) + [""]
        return []

    # -- proofs ---------------------------------------------------------------------
    def proof_reports(self) -> list:
        if self._proofs is None:
            if self.report is not None and self.report.proofs:
                self._proofs = list(self.report.proofs)
            else:
                self._proofs = _static_proofs(self.spec)
        return self._proofs

    def theorem_status(self, rep, th) -> str:
        if not th.has_proof:
            return "⚠️ **Stated without a proof** — nothing backs this claim"
        st = th.status
        if not rep.tlapm_ran or st in (None, "not_run"):
            return "❔ **Not checked** — the proof checker (TLAPS) was not run, so this proof is unverified"
        if st == "proved":
            return "✅ **Proved by TLAPS for all sizes**"
        if st == "failed":
            n = len(self._theorem_obligations(rep, th, "failed"))
            return f"❌ **{_plural(n, 'proof step') if n else 'Some proof steps'} failed** — the proof does not go through"
        if st in ("partial", "omitted"):
            return "⚠️ **Steps skipped** — parts of the proof are OMITTED, so it is incomplete"
        return "❔ **Unknown** — the proof checker's result could not be read"

    @staticmethod
    def _theorem_obligations(rep, th, status: str | None = None) -> list:
        if th.loc is None:
            return []
        return [o for o in rep.obligations if o.loc is not None and o.loc.file == th.loc.file
                and th.loc.line <= o.loc.line <= th.loc.end_line and (status is None or o.status == status)]

    def proofs_section(self) -> list[str]:
        reports = [r for r in self.proof_reports() if r.theorems]
        if not reports:
            return []
        out = ['## <a id="proofs"></a>Proofs', ""]
        out += alert("NOTE", [
            "**How to read a proof.** The model checker tries one small setup (the sizes above). A proof checked "
            "by TLAPS covers **every possible size** — but only if every step is actually checked and nothing is "
            "skipped. Safety proofs usually have three parts:",
            "",
            "- **Base case** — the rule (strengthened if needed) holds at the start;",
            "- **Inductive step** — every possible step keeps it true;",
            "- **Wrap-up** — therefore it holds forever, so the rule you care about always holds."]) + [""]
        for rep in reports:
            mod = rep.module
            where = f" ({code(_basename_of(rep.path))})" if rep.path else ""
            out += [f'### <a id="proofmod-{_slug(mod)}"></a>Proofs in {code(mod)}{where}', ""]
            if rep.tlapm_ran:
                out += [f"Proof checker result for {code(mod)}: {code(rep.tlapm_summary or '(no summary)')}"
                        + (f" (TLAPS {_plain(rep.tlapm_version)})" if rep.tlapm_version else ""), ""]
            else:
                out += [f"The proofs in {code(mod)} have **not** been checked by TLAPS.", ""]
            parts = {"init_implies": "Base case", "inductive_step": "Inductive step", "spec_implies_always": "Wrap-up"}
            shaped = [(parts[t.shape], t) for t in rep.theorems if t.shape in parts]
            if shaped:
                out += table(["Part", "Theorem", "Status"],
                             [[p, f"[{code(t.name or t.kind)}](#{self._thm_anchor(t)})",
                               self.theorem_status(rep, t)] for p, t in shaped]) + [""]
            for th in rep.theorems:
                out += self.theorem_card(rep, th)
            out += self.proof_assumptions(rep)
            for ind in rep.inductive_invariants:
                out += self.inductive_card(ind, mod)
        return out

    @staticmethod
    def _thm_anchor(th) -> str:
        return "thm-" + _slug(th.module) + "-" + _slug(th.name or str(th.loc.line if th.loc else 0))

    def theorem_card(self, rep, th) -> list[str]:
        name = th.name or f"{th.kind} at line {th.loc.line if th.loc else '?'}"
        anchor = self._thm_anchor(th)
        out = [f'#### <a id="{anchor}"></a>📜 {code(name)} <sub>{_plain(th.kind.lower())}</sub>', ""]
        out += [self.theorem_status(rep, th), ""]
        out += self.author_note(getattr(th, "doc", None))
        if th.statement is not None:
            out += ["**Claims:**", "", self.prose(th.statement), ""]
        out += self.theorem_refers(rep, th)
        if th.shape == "spec_implies_always" and th.invariant_name:
            out += self.proves_what(th)
        omitted = self._omitted_steps(th.proof) if th.proof else []
        if th.omitted or omitted:
            out += alert("WARNING", ["**Escape hatch:** part of this proof is skipped with `OMITTED`, so TLAPS "
                                     "accepts it without checking: "
                                     + (", ".join(code(x) for x in omitted) if omitted and omitted != ["(proof)"]
                                        else "the whole proof") + "."]) + [""]
        failed = self._theorem_obligations(rep, th, "failed")
        for o in failed:
            where = f" at line {o.loc.line}" if o.loc else ""
            out += [f"- ❌ Step {code(o.step or '?')}{where} failed" + (f": {code(' '.join(o.message.split())[:300])}" if o.message else "")]
        if failed:
            out.append("")
        if th.proof is not None:
            root = th.proof
            if not root.label and root.kind == "step" and root.children:
                steps = [line for c in root.children for line in self._outline(c, 0)]
            else:
                steps = self._outline(root, 0)
            if steps:
                out += ["<details><summary>Proof outline</summary>", ""] + steps + ["", "</details>", ""]
        out += self.show_tla(th.tla)
        return out

    def proves_what(self, th) -> list[str]:
        inv, spec_name = th.invariant_name, th.spec_name
        out = [f"**Proves {self.name_link('def', inv)} — is that the rule you care about?**", ""]
        warn = []
        model = self.spec.model
        if model and model.specification and spec_name and spec_name != model.specification:
            warn.append(f"It is proved for the behavior {code(spec_name)}, but the model checker uses "
                        f"{code(model.specification)}. If {code(spec_name)} allows fewer behaviors, the proof says less.")
        if inv in self.type_invariants:
            warn.append("This is only a data-shape rule; it says nothing about correct behavior.")
        elif self.invariants and inv not in self.invariants and inv not in self.cfg_invariants:
            warn.append("This rule is not one of the rules the model checker checks.")
        if warn:
            out += alert("WARNING", warn) + [""]
        elif inv in self.cfg_invariants:
            same = (model is not None and spec_name is not None and spec_name == model.specification)
            out += [f"✅ It is one of the rules the model checker checks"
                    + (f", and the proof is about the same behavior ({code(spec_name)})." if same else "."), ""]
        strengthened = {i for r in self.proof_reports() for i in r.inductive_invariants}
        others = [n for n in self.invariants if n != inv and n not in strengthened]
        if others:
            out += ["Not covered by this proof: " + ", ".join(self.name_link("def", n) for n in others) + ".", ""]
        return out

    def _omitted_steps(self, step) -> list[str]:
        out = []
        if step.kind == "omitted":
            out.append(step.label or "(proof)")
        for c in step.children:
            found = self._omitted_steps(c)
            if found and c.kind == "omitted" and not c.label and step.label:
                found = [step.label]
            out += found
        return sorted(set(out), key=out.index)

    def _outline(self, step, depth: int) -> list[str]:
        st_icon = {"proved": "✅", "failed": "❌", "omitted": "⚠️", "trivial": "✅"}.get(step.status or "", "")
        kind_words = {"by": "by", "obvious": "obvious", "omitted": "**OMITTED (not checked)**", "qed": "conclusion",
                      "suffices": "it suffices to show", "case": "case", "pick": "pick", "have": "have",
                      "take": "take", "witness": "witness", "step": ""}
        text = prose_text(step.statement, self.linker) if step.statement else ""
        word = kind_words.get(step.kind, step.kind)
        if word and text.lower().startswith(word.lower()):
            word = ""  # the English already says "Case: ..."
        head = " ".join(x for x in (st_icon, code(step.label) if step.label else "", word) if x)
        line = f"{'  ' * depth}- {head}" + (f": {text}" if text else "")
        refs = [code(u) for u in step.uses] + [self.name_link("def", d) for d in step.defs]
        if refs:
            line += " — using " + ", ".join(refs)
        lines = [line]
        for c in step.children:
            lines += self._outline(c, depth + 1)
        return lines

    def proof_assumptions(self, rep) -> list[str]:
        if not rep.assumptions and not rep.axioms:
            return []
        out = ["**What the proofs take for granted** (assumptions are not proved; if one is false, the proof "
               "means nothing):", ""]
        out += [self.prose(p) for p in rep.assumptions]
        out += [f"- ⚠️ Axiom (accepted without proof): {code(' '.join(a.split()))}" for a in rep.axioms]
        return out + [""]

    def inductive_card(self, name: str, module: str) -> list[str]:
        d = self.defs.get(name)
        out = [f'#### <a id="ind-{_slug(module)}-{_slug(name)}"></a>🧱 The strengthened rule {code(name)}', ""]
        out += ["The proof does not use the rule you care about directly: it proves a *stronger* rule that is "
                "preserved by every step on its own (an *inductive invariant*).", ""]
        conj = _call("invariant_conjuncts", self.spec, name, default=[]) or []
        known = set(self.invariants) | set(self.type_invariants)
        if conj:
            core = [(t, p) for t, p in conj if " ".join(t.split()) in known]
            extra = [(t, p) for t, p in conj if " ".join(t.split()) not in known]
            if core:
                out += ["**Includes the rules:** " + ", ".join(self.name_link("def", " ".join(t.split())) for t, _ in core), ""]
            if extra:
                out += ["**Extra facts the proof needed** (each must also always be true; read them — a wrong "
                        "extra fact would make the proof fail, a too-weak one would not prove anything):", ""]
                out += [self.prose(p) for _, p in extra] + [""]
        elif d is not None:
            expl = self.explanation(name)
            if expl is not None:
                out += [self.prose(expl), ""]
        for res in (self.report.inductiveness if self.report else []):
            if res.invariant == name:
                out += self.inductiveness_block(res)
        if d is not None:
            out += self.show_tla(d.source)
        return out

    def inductiveness_block(self, res: InductivenessResult) -> list[str]:
        n = f" ({res.states_checked:,} starting states checked)" if res.states_checked else ""
        if res.inductive is True:
            return [f"✅ **The model checker confirms it is inductive** for these sizes: starting from *any* state "
                    f"where it holds (reachable or not), every step keeps it true{n}.", ""]
        if res.inductive is None:
            return [f"❔ Could not check whether it is inductive." + (f" {_plain(res.note)}" if res.note else ""), ""]
        out = alert("WARNING", [
            "**Not inductive on its own (a \"counterexample to induction\").** The pair of states below is "
            "**not a bug in the system**: the first state is usually impossible in the real system, but the rule "
            "alone does not rule it out. A proof by induction needs extra facts that exclude it."
            + (f" {_plain(res.note)}" if res.note else "")]) + [""]
        if len(res.cti) >= 2:
            before, after = res.cti[0].values, res.cti[1].values
            act = res.cti_action or res.cti[1].action
            out += [f"Before → after one {self.name_link('action', act) if act else 'step'} step (✱ = changed):", ""]
            out += self.before_after_table(before, after, changed_only=False)
        return out

    # -- mutations -------------------------------------------------------------------
    def mutations_section(self) -> list[str]:
        muts = self.report.mutations if self.report else []
        if not muts:
            return []
        out = ['## <a id="mutations"></a>Would the checks notice a bug?', ""]
        out += ["To test the tests, the tool planted small bugs in copies of the model and re-ran the checks. "
                "A good set of rules catches every planted bug; an unnoticed one means the rules miss that "
                "kind of mistake.", ""]
        rows = []
        for m in muts:
            change = prose_text(m.description, self.linker)
            if m.tla:
                change += "<br>Removed: " + code(" ".join(m.tla.split()))
            if m.caught is True:
                if m.caught_by == "deadlock":
                    by = "the stuck-state (deadlock) check"
                elif m.caught_by:
                    by = self.name_link("def", m.caught_by)
                else:
                    by = "a check"
                res = "✅ caught by " + by
            elif m.caught is False:
                res = "⚠️ **not noticed** — no rule fails"
            else:
                res = "❔ the check did not finish"
            if m.note:
                res += "<br>" + _plain(m.note)
            rows.append([change, self.name_link("action", m.action), res])
        out += table(["Planted change", "In action", "Result"], rows) + [""]
        return out





    # -- setups (.cfg files) ---------------------------------------------------------
    def setup_label(self, cfg_path: str) -> str:
        """Short name of a setup: its file stem without the model's name (``Deep``), or ``default``."""
        stem = os.path.splitext(_basename_of(cfg_path))[0]
        stems = [os.path.splitext(_basename_of(p))[0] for p in self._setup_paths()]
        prefix = os.path.commonprefix(stems) if len(stems) > 1 else ""
        if len(prefix) < 4 or not stem.startswith(prefix):
            prefix = self.spec.root if stem.startswith(self.spec.root) else ""
        return stem[len(prefix):].lstrip("_-") or "default"

    def setup_header(self) -> list[str]:
        model = self.spec.model
        if model is None or not model.path:
            return [f"Model {code(self.spec.root)} — *no setup (`.cfg` file): nothing can be checked as is*", ""]
        cfg = _basename_of(model.path)
        out = [f"Model {code(self.spec.root)} — setup **{_plain(self.setup_label(model.path))}** ({code(cfg)})", ""]
        setups = self._compare_setups([model.path])
        note = setups[0].note if setups else None
        if note:
            out += ["> 💬 *Note at the top of the setup file (written by its author, not verified):* "
                    + self.md(note), ""]
        return out

    def _compare_setups(self, paths: list[str]) -> list:
        try:
            from tlaviz.setups import compare_setups

            return list(compare_setups(paths, self.spec))
        except Exception:
            return []

    def _setup_paths(self) -> list[str]:
        """Paths of all setups given with --all-models (keys of all_reports, resolved next to the spec)."""
        if not self._all_reports:
            return []
        root = self.spec.root_module
        folder = os.path.dirname(root.path) if root is not None and root.path else "."
        return [c if os.path.isabs(c) else os.path.join(folder, c) for c in sorted(self._all_reports)]

    def setups_table(self) -> list[str]:
        paths = self._setup_paths()
        if len(paths) < 2:
            return []
        setups = self._compare_setups(paths)
        if not setups:
            return []
        out = ['### <a id="setups"></a>Setups of this model', ""]
        out += ["The model (`.tla`) is the same in every setup; each setup (`.cfg` file) picks the sizes, the "
                "behavior to explore and the rules to check. \"Passed\" only ever means *passed in these setups*.", ""]
        gr = self.guarantee_report()
        all_rules = sorted({n for s in setups for n in s.invariants + s.properties})
        rows = []
        for st in setups:
            diff = [f"{code(c.name)} = {_plain(c.phrase)}" for c in st.constants if c.differs]
            behavior = code(st.behavior) + (" with fairness" if st.fairness else (" (no fairness)" if st.fairness is False else ""))
            checked = len(set(st.invariants + st.properties))
            result = self._setup_result(st, gr)
            rows.append([f"[**{_plain(self.setup_label(st.cfg))}**](#setup-{_slug(self.setup_label(st.cfg))})<br>{code(_basename_of(st.cfg))}",
                         "<br>".join(diff) or "—", behavior, "✅" if st.deadlock_checked else "❌ off",
                         f"{checked}/{len(all_rules)}", result])
        out += table(["Setup", "Differing sizes", "Behavior", "Stuck-state check", "Rules checked", "Result"], rows) + [""]
        out += ["Each setup is described in [The setups one by one](#setup-details).", ""]
        return out

    def _setup_result(self, st, gr) -> str:
        rep = (self._all_reports or {}).get(_basename_of(st.cfg))
        tlc = _tlc_of(rep)
        if tlc is None or not hasattr(tlc, "status"):
            return "⏳ not run"
        n = tlc.stats.distinct if tlc.stats else None
        if tlc.status == "ok":
            return "✅ passed" + (f" ({n:,} states)" if n is not None else "")
        if tlc.status in ("invariant_violated", "property_violated", "deadlock"):
            return "❌ " + {"invariant_violated": "rule broken", "property_violated": "promise broken",
                            "deadlock": "gets stuck"}[tlc.status] + (f": {code(tlc.violated)}" if tlc.violated else "")
        return f"⚠️ {_plain(tlc.status)}"


    def setup_sections(self) -> list[str]:
        """One short section per setup (only its parameters, checks and result - no rule cards)."""
        paths = self._setup_paths()
        if len(paths) < 2:
            return []
        setups = self._compare_setups(paths)
        if not setups:
            return []
        primary = _basename_of(self.spec.model.path) if self.spec.model and self.spec.model.path else None
        out = ['## <a id="setup-details"></a>The setups one by one', ""]
        out += ["What each setup (`.cfg` file) chooses and what it found. The rules and steps themselves are "
                "described once, above; the names below link to them.", ""]
        for st in setups:
            out += self.setup_detail(st, is_primary=_basename_of(st.cfg) == primary)
        return out

    def setup_detail(self, st, *, is_primary: bool) -> list[str]:
        label = self.setup_label(st.cfg)
        cfg = _basename_of(st.cfg)
        out = [f'### <a id="setup-{_slug(label)}"></a>Setup **{_plain(label)}** ({code(cfg)})'
               + (" — *the setup this guide was written for*" if is_primary else ""), ""]
        if st.note:
            out += ["> 💬 *Author's note (unverified):* " + self.md(st.note), ""]
        rows = []
        for c in st.constants:
            if c.value.startswith("<-"):
                target = c.value[2:].strip()
                value = "replaced by " + self.name_link("def", target)
            else:
                value = code(c.value) + (f" — {_plain(c.phrase)}" if c.phrase and c.phrase != c.value else "")
            rows.append([code(c.name) + (" ✱" if c.differs else ""), value])
        if rows:
            out += ["**Sizes and values** (✱ = differs between setups):", ""]
            out += table(["Constant", "Value"], rows) + [""]
        fair = {True: " with fairness assumptions", False: " without fairness"}.get(st.fairness, "")
        facts = [f"**Behavior explored:** {code(st.behavior)}{fair}",
                 "**Stuck states:** " + ("checked" if st.deadlock_checked else "**not** checked (deadlock checking is off)")]
        if st.constraints:
            facts.append("**Exploration limited by:** " + ", ".join(self.name_link("def", c) for c in st.constraints))
        if st.symmetry:
            facts.append("**Symmetry:** " + self.name_link("def", st.symmetry))
        rules = list(dict.fromkeys(st.invariants + st.properties))
        facts.append("**Checks:** " + (", ".join(self.name_link("def", r) for r in rules) if rules else "*no rules*"))
        out += [f"- {f}" for f in facts] + [""]
        for e in st.errors:
            out += [f"⚠️ {_plain(e)}", ""]
        out += ["**Result:** " + self._setup_result(st, self.guarantee_report()), ""]
        rep = (self._all_reports or {}).get(cfg)
        tlc = _tlc_of(rep)
        if tlc is not None and tlc.trace and tlc.status in ("invariant_violated", "property_violated", "deadlock"):
            if is_primary and self.violation_trace() is not None:
                out += ["See [What went wrong](#wrong) for the full story.", ""]
            else:
                with self.annotating():
                    out += [f"<details><summary>What went wrong in setup {_plain(label)}</summary>", "",
                            self._numbered(narrate_trace(self.spec, tlc)), ""]
                    what = {"invariant_violated": f"Then the rule {self.name_link('def', tlc.violated or '?')} is false.",
                            "property_violated": f"The promise {self.name_link('def', tlc.violated or '?')} is never fulfilled.",
                            "deadlock": "Then no step is possible: the system is stuck."}[tlc.status]
                    out += [f"**{what}**", "", "</details>", ""]
        return out

    # -- guarantees -------------------------------------------------------------------
    _BADGES = {
        "proved": ("🟢", "Proved for every size"),
        "checked": ("🔵", "Checked in every state of this setup"),
        "partial": ("🟡", "Partially checked — nothing guaranteed"),
        "broken": ("🔴", "Broken"),
        "unchecked": ("⚪", "Not checked"),
        "not_listed": ("➖", "Not in this setup"),
    }
    _EVIDENCE_ICON = {"proof": "📜", "model_check": "🔎", "partial_check": "⏳", "violation": "❌",
                      "not_run": "⏸", "not_listed": "➖"}
    def guarantee_report(self):
        if self._guarantees is not None:
            return self._guarantees or None
        try:
            from tlaviz.guarantees import guarantees
        except Exception:  # pragma: no cover
            self._guarantees = False
            return None
        reports = self._all_reports
        if reports is None:
            cfg = None
            if self.report is not None and self.report.cfg_path:
                cfg = _basename_of(self.report.cfg_path)
            elif self.spec.model is not None and self.spec.model.path:
                cfg = _basename_of(self.spec.model.path)
            reports = {cfg: self.report} if cfg else {}
        try:
            self._guarantees = guarantees(self.spec, reports, proofs=self.proof_reports())
        except Exception:
            self._guarantees = False
        return self._guarantees or None

    def guarantee_rule_link(self, g) -> str:
        if g.kind == "refinement" and self.refinements():
            return f"[{code(g.name)}](#refines)"
        return self.name_link("def", g.name)

    def guarantees_section(self) -> list[str]:
        gr = self.guarantee_report()
        if gr is None or not (gr.guarantees or gr.not_guaranteed):
            return []
        out = ['## <a id="guarantees"></a>What is guaranteed about this system', ""]
        out += ["Every rule the model states, grouped by how strongly it is established: "
                + " · ".join(f"{e} {t}" for k, (e, t) in self._BADGES.items() if k != "not_listed")
                + ". Only 🟢 and 🔵 are real guarantees; 🟢 holds for systems of **any** size, 🔵 only for the "
                "sizes that were checked.", ""]
        if self.report is None and not any(r is not None for r in (self._all_reports or {}).values()):
            out += alert("NOTE", ["**Nothing has been checked yet** (no model-checker or proof-checker run), so "
                                  "nothing below is guaranteed yet — this only lists what the model *claims*. "
                                  "Run `tlaviz review` without `--static` to find out."]) + [""]
        order = ["broken", "proved", "checked", "partial", "unchecked"]
        groups: dict[str, list] = {}
        for g in gr.guarantees:
            groups.setdefault(g.strength, []).append(g)
        for strength in order + sorted(k for k in groups if k not in order):
            items = groups.get(strength)
            if not items:
                continue
            emoji, label = self._BADGES.get(strength, ("❔", strength))
            out += [f"### {emoji} {label} ({len(items)})", ""]
            for g in items:
                out += self.guarantee_block(g)
        if gr.not_guaranteed:
            out += ['### <a id="not-guaranteed"></a>What is NOT guaranteed', ""]
            known = {f.id: f for f in self.findings}
            for ng in gr.not_guaranteed:
                line = f"- ⚠️ {self.md(ng.text)}"
                if ng.finding_id and ng.finding_id in known:
                    line += f" ([details](#{self.finding_anchor(known[ng.finding_id])}))"
                out.append(line)
            out.append("")
        out += self.setups_table()
        if len(gr.models) > 1:
            out += self.guarantee_matrix(gr)
        return out

    def guarantee_block(self, g) -> list[str]:
        emoji, _label = self._BADGES.get(g.strength, ("❔", g.strength))
        kind = {"invariant": "always true", "type": "data shape", "property": "over time",
                "refinement": "behaves like the simple spec"}.get(g.kind, "rule")
        d = self.defs.get(g.name)
        out = [f"#### {emoji} {self.guarantee_rule_link(g)} · {kind} — {_label}", ""]
        title = self.author_title(d) if d is not None else (self.first_sentence(g.doc) if g.doc else None)
        if title:
            out += [self.md(title) + self.UNVERIFIED, ""]
        checks = self.rule_headline(g.name)
        if checks is None and g.statement is not None and not g.statement.children and g.statement.role != "if":
            checks = self.ptext(g.statement)
        if checks:
            out += [f"**What the formula actually checks:** {checks}"]
        elif g.statement is not None:
            out += ["**What the formula actually checks:**", "", prose_to_markdown(g.statement, linker=self.linker)]
        out += ["", f"<sub>{self.md(g.headline)}</sub>", ""]
        for e in g.evidence:
            icon = self._EVIDENCE_ICON.get(e.kind, "•")
            line = f"- {icon} {code(e.source)}"
            if e.detail:
                line += f": {self.md(e.detail)}"
            if e.via:
                line += f" *({self.md(e.via)})*"
            if e.scope:
                line += " — sizes: " + "; ".join(prose_text(p, self.linker) for p in e.scope)
            out.append(line)
        if g.evidence:
            out.append("")
        known = {f.id: f for f in self.findings}
        # Weak spots only matter for something that is established at least partially.
        weak = g.weaknesses if g.strength in ("proved", "checked", "partial") else []
        if weak:
            out.append("> **Weak spots:**")
            for w in weak:
                line = f"> - ⚠️ {self.md(w.text)}"
                if w.finding_id and w.finding_id in known:
                    line += f" ([details](#{self.finding_anchor(known[w.finding_id])}))"
                out.append(line)
            out.append("")
        return out

    def guarantee_matrix(self, gr) -> list[str]:
        out = ['### <a id="guarantee-matrix"></a>Rules × setups', ""]
        out += ["Which setup establishes which rule (rows: rules; columns: setups).", ""]
        proof_col = any(e.kind == "proof" for g in gr.guarantees for e in g.evidence)
        stems = [m[:-4] if m.endswith(".cfg") else m for m in gr.models]
        prefix = os.path.commonprefix(stems)
        short = [st[len(prefix):] for st in stems]
        if prefix and all(short) and len(prefix) >= 4:
            out += [f"Setup names are shown without their common prefix {code(prefix)} and the `.cfg` ending.", ""]
            labels = short
        else:
            labels = gr.models
        header = ["Rule"] + [code(m) for m in labels] + (["Proof"] if proof_col else [])
        rows = []
        for g in gr.guarantees:
            row = [self.guarantee_rule_link(g)]
            for m in gr.models:
                st = gr.matrix.get(g.name, {}).get(m, "not_listed")
                emoji, label = self._BADGES.get(st, ("❔", st))
                row.append(f"{emoji} {label.split(' —')[0]}")
            if proof_col:
                row.append("🟢 proved" if any(e.kind == "proof" for e in g.evidence) else "—")
            rows.append(row)
        out += table(header, rows) + [""]
        return out


    # -- what a theorem refers to ---------------------------------------------------
    def theorem_refers(self, rep, th) -> list[str]:
        """Spell out what a standard-shape theorem talks about: the starting state, the
        (strengthened) rule, the possible steps, the behavior."""
        out: list[str] = []
        if th.shape == "init_implies":
            out += self.starting_state_block()
        if th.shape == "spec_implies_always":
            spec_name = th.spec_name or "Spec"
            out += [f"**The behavior {self.name_link('def', spec_name)}** starts in the starting state "
                    "and then only takes the steps listed below (or steps that change nothing).", ""]
            out += self.starting_state_block()
            out += self.steps_block()
        if th.shape == "inductive_step":
            out += self.steps_block()
        if th.invariant_name:
            out += self.rule_parts_block(th.invariant_name, strengthened=th.invariant_name in rep.inductive_invariants)
        return out

    def _initial_states(self):
        if self._init_states is None:
            self._init_states = []
            if self.report is not None and self.report.spec_path:
                try:
                    from tlaviz.tlc import initial_states

                    self._init_states = list(initial_states(self.report.spec_path, self.report.cfg_path) or [])
                except Exception:
                    self._init_states = []
        return self._init_states

    def starting_state_block(self) -> list[str]:
        init = self.spec.model.init if self.spec.model and self.spec.model.init else None
        if init is None:
            init = next((d.name for d in self.defs.values() if "init" in d.roles), "Init")
        head = f"**The starting state** ({self.name_link('def', init)}):"
        states = self._initial_states()
        if states:
            vars_ = sorted({k for st in states for k in st.values})
            if len(states) == 1:
                return [head, ""] + self.value_table(states[0].values)
            rows = []
            for k in vars_:
                vals = []
                for st in states:
                    if k in st.values and st.values[k] not in vals:
                        vals.append(st.values[k])
                text = code(friendly_value(vals[0])) if len(vals) == 1 else \
                    "one of " + ", ".join(code(friendly_value(v)) for v in vals)
                rows.append([self.name_link("var", k), self.type_of(k, vals[0] if vals else None), text])
            return [head, "", f"The model allows **{len(states):,} different starting states**; the values each "
                              "variable can start with are:", ""] + \
                table(["Variable", "Type", "Allowed values"], rows) + [""]
        rows = []
        for v in self.variables:
            vs = self.var_summaries.get(v)
            if vs is None or vs.initial is None:
                continue
            init_text = self.ptext(vs.initial)
            if init_text.lower().startswith("starts as "):
                init_text = init_text[len("starts as "):]
            tag = getattr(vs, "type_tag", None)
            rows.append([self.name_link("var", v), code(tag) if tag else "", init_text])
        if not rows:
            return [head, "", "*The starting values could not be described; see the TLA+ of the starting state.*", ""]
        return [head, "", "*(read from the specification; the model checker has not enumerated the starting states)*", ""] + \
            table(["Variable", "Type", "Starts as"], rows) + [""]

    def steps_block(self) -> list[str]:
        if not self.actions:
            return []
        out = ["**A step** is one of these (or a step that changes nothing):", ""]
        for d in self.actions:
            text = self.step_summary(d.name)
            self._mentioned.add(d.name)
            out.append(f"- {self.name_link('action', d.name)}" + (f" — {text}" if text else ""))
        return out + [""]

    def rule_parts_block(self, name: str, *, strengthened: bool) -> list[str]:
        conj = _call("invariant_conjuncts", self.spec, name, default=[]) or []
        if not conj:
            return []
        known = set(self.invariants) | set(self.type_invariants)
        out = [f"<details><summary>What {code(name)} says ({_plural(len(conj), 'part')})</summary>", ""]
        for tla, prose in conj:
            ref = " ".join(tla.split())
            if ref in known:
                out.append(f"- the rule {self.name_link('def', ref)}")
            else:
                label = " — *extra fact the proof needed*" if strengthened else ""
                out.append(f"- {self.ptext(prose) if prose else code(ref)}{label}")
                for c in (prose.children if prose else []):
                    out.append(prose_to_markdown(c, depth=1, linker=self.linker))
        return out + ["", "</details>", ""]

    def ptext(self, p: Prose) -> str:
        return prose_text(p, self.linker)

    # -- refinement ------------------------------------------------------------------
    def refinements(self) -> list:
        if self._refinements is None:
            found = getattr(self.report, "refinements", None) if self.report is not None else None
            if not found:
                found = _static_refinements(self.spec)
            self._refinements = list(found or [])
        return self._refinements

    def abstract_guide(self, ref):
        """A guide for the simple spec itself (anchors prefixed with ``abs-<module>-``)."""
        key = ref.abstract_module
        if key not in self._abstract:
            g = None
            if ref.abstract_path:
                try:
                    from tlaviz.analyze import analyze

                    abs_spec = analyze(ref.abstract_path, None)
                    if abs_spec.root_module is not None:
                        g = _Guide(abs_spec, None, None)
                        g.prefix = f"abs-{_slug(key)}-"
                except Exception:  # pragma: no cover - tools missing
                    g = None
            self._abstract[key] = g
        return self._abstract[key]

    def refinement_status(self, ref) -> tuple[str, str]:
        """(verdict, chip) for the refinement claim."""
        st = ref.status
        if st is None:
            claim_props = [c for c in ref.claim_definitions if c in self.cfg_properties]
            tlc = self.tlc
            if not claim_props:
                st = "unchecked" if not ref.checked_by_theorem else "unknown"
            elif tlc is None:
                st = "not_run"
            elif tlc.status == "ok":
                st = "holds"
            elif tlc.status == "property_violated" and tlc.violated in claim_props + [None]:
                st = "violated"
            else:
                st = "unknown"
        cfg_name = _basename_of(self.spec.model.path) if self.spec.model and self.spec.model.path else None
        if st == "holds":
            return "ok", ("✅ **Holds** — the model checker confirmed that every behavior of this model, seen "
                          "through the mapping below, is a behavior of the simple spec (for the sizes of this setup)")
        if st == "violated":
            return "error", "❌ **Broken** — the model does something the simple spec does not allow; see [What went wrong](#wrong)"
        if st == "not_run":
            return "unknown", (f"⏳ **Not checked yet** — this setup{f' ({code(cfg_name)})' if cfg_name else ''} "
                               "checks the claim, but the model checker has not been run")
        if st == "unchecked":
            if ref.checked_by_cfg or ref.checked_by_theorem:
                where = ", ".join(code(c) for c in ref.checked_by_cfg + ref.checked_by_theorem)
                return "warning", (f"⚠️ **Not checked by the setup you are reviewing** — it is only checked "
                                   f"by {where}")
            return "warning", "⚠️ **Nothing checks this claim** — it is only a statement in the spec"
        tlc = self.tlc
        if tlc is not None and tlc.status in ("invariant_violated", "property_violated", "deadlock"):
            return "unknown", ("❔ **Not established** — the model checker stopped at another failure first "
                               "(see [What went wrong](#wrong)), so the claim was only checked up to that point")
        return "unknown", "❔ **Unknown** — the check did not establish whether the claim holds"

    def refinement_trust(self) -> TrustQuestion:
        verdicts = []
        answers = []
        for ref in self.refinements():
            verdict, chip = self.refinement_status(ref)
            if verdict == "ok" and (ref.abstract_actions_never_matched or ref.abstract_variables_never_changing):
                verdict = "warning"
                chip += "; but parts of the simple spec are never exercised"
            verdicts.append(verdict)
            answers.append(f"{code(ref.abstract_module)}: " + re.sub(r"\*\*|\[|\]\(#[^)]*\)", "", chip))
        order = ["error", "warning", "unknown", "info", "ok"]
        verdict = min(verdicts, key=order.index) if verdicts else "info"
        return TrustQuestion("refinement", "Does it really behave like the simpler spec?", verdict, " ".join(answers))

    def refinement_section(self) -> list[str]:
        refs = self.refinements()
        if not refs:
            return []
        out: list[str] = []
        shown: set[str] = set()
        for i, ref in enumerate(refs):
            anchor = "refines" if i == 0 else f"refines-{_slug(ref.instance_name or str(i))}"
            via = f" (through {code(ref.instance_name)})" if ref.instance_name and len(refs) > 1 else ""
            out += [f'## <a id="{anchor}"></a>This model claims to behave like a simpler spec: '
                    f'{code(ref.abstract_module)}{via}', ""]
            out += self.refinement_block(ref, show_abstract=ref.abstract_module not in shown)
            shown.add(ref.abstract_module)
        return out

    def refinement_block(self, ref, *, show_abstract: bool = True) -> list[str]:
        impl = code(ref.impl_module)
        out = alert("IMPORTANT", [
            f"**Why this matters.** {impl} is the detailed design. {code(ref.abstract_module)} is a much simpler "
            "description of what the system should look like from the outside. The claim is: *every* behavior "
            "of the detailed model, viewed through the mapping below, is a behavior the simple spec allows.",
            "",
            "So if the claim is checked and holds, the most important thing to review is the **simple spec**: "
            "do you agree that it describes what the system must do? The detailed model then inherits its "
            "guarantees."]) + [""]
        verdict, chip = self.refinement_status(ref)
        out += [chip, ""]
        claims = ", ".join(self.name_link("def", c) for c in ref.claim_definitions)
        facts = []
        if claims:
            facts.append(f"The claim is written as {claims}" + (f" (instance {code(ref.instance_name)})" if ref.instance_name else "") + ".")
        if ref.checked_by_cfg:
            facts.append("Checked as a model-checker property in: " + ", ".join(code(c) for c in ref.checked_by_cfg) + ".")
        if ref.checked_by_theorem:
            facts.append("Stated as a theorem: " + ", ".join(code(t) for t in ref.checked_by_theorem) + ".")
        if ref.abstract_has_fairness and not ref.claim_includes_fairness:
            facts.append("⚠️ The simple spec also promises progress (fairness), but the claim checked here does not "
                         "include it: only *what may happen* is compared, not *that it eventually happens*.")
        elif not ref.abstract_has_fairness:
            facts.append("ℹ️ The simple spec only describes what *may* happen (safety); it makes no promise that "
                         "anything eventually happens.")
        out += [f"- {f}" for f in facts] + [""]
        if ref.abstract_actions_never_matched:
            out += alert("WARNING", ["**Never exercised:** no implementation step ever performs these simple-spec "
                                     "steps: " + ", ".join(code(a) for a in ref.abstract_actions_never_matched)
                                     + ". The claim is then true without the implementation ever doing them."]) + [""]
        if ref.abstract_variables_never_changing:
            out += alert("WARNING", ["**Never changes:** these simple-spec variables keep their initial value in "
                                     "every checked behavior: "
                                     + ", ".join(code(v) for v in ref.abstract_variables_never_changing)
                                     + ". Check the mapping — a constant mapping makes the claim trivially true."]) + [""]
        for n in ref.notes:
            out += [f"*{_plain(n)}*", ""]
        if show_abstract:
            out += self.abstract_spec_block(ref)
        else:
            out += [f"The simple spec {code(ref.abstract_module)} is described [above](#refines).", ""]
        out += self.mapping_block(ref)
        out += self.correspondence_block(ref)
        return out

    def abstract_spec_block(self, ref) -> list[str]:
        g = self.abstract_guide(ref)
        where = f" ({code(_basename_of(ref.abstract_path))})" if ref.abstract_path else ""
        out = [f"### The simple spec{where}: what you need to agree with", ""]
        if g is None:
            return out + ["*The simple spec could not be read.*", ""]
        root = g.spec.root_module
        if root is not None and root.doc:
            out += g.author_note(root.doc)
        if g.variables:
            rows = []
            for v in g.variables:
                vs = g.var_summaries.get(v)
                kind = prose_text(vs.type_prose, g.linker) if vs and vs.type_prose else ""
                init = prose_text(vs.initial, g.linker) if vs and vs.initial else ""
                if init.lower().startswith("starts as "):
                    init = init[len("starts as "):]
                doc = g.md(vs.doc) if vs and vs.doc else ""
                tag = getattr(vs, "type_tag", None) if vs is not None else None
                rows.append([f'<a id="{g.prefix}var-{v}"></a>{code(v)}', code(tag) if tag else "",
                             "<br>".join(x for x in (doc, kind) if x), init])
            out += [f"It keeps track of {_plural(len(g.variables), 'thing')}:", ""]
            out += table(["Data", "Type", "What it holds", "Starts as"], rows) + [""]
        d = g.design()
        if d is not None:
            out += [fence(mermaid.design_diagram(d), "mermaid"), ""]
        else:
            graph = mermaid.action_variable_graph(g.spec)
            if graph:
                out += ["Which steps change which data (solid arrows):", "", fence(graph, "mermaid"), ""]
        if g.actions:
            out += [f"**What can happen in the simple spec** — in each step one of these "
                    f"{_plural(len(g.actions), 'action')} happens:", ""]
            for act in g.actions:
                card = g.action_card(act)
                out += [line.replace("### ", "#### ", 1) if line.startswith("### ") else line for line in card]
        terms = g.glossary_section(heading="<details><summary>Terms used by the simple spec</summary>", entry_level="####")
        if terms:
            out += terms + ["</details>", ""]
        return out

    def mapping_block(self, ref) -> list[str]:
        out = ["### How the detailed model maps onto the simple spec", ""]
        entries = [m for m in ref.mapping if m.kind == "variable"]
        if not entries:
            return out + ["*No mapping was found.*", ""]
        out += ["Each piece of the simple spec's state is *computed* from the detailed model's state. Arrows show "
                "which detailed data each simple-spec variable is computed from (purple boxes name the formula; "
                "dashed = the same variable under the same name).", ""]
        out += [fence(mermaid.mapping_diagram(ref, self.design_raw()), "mermaid"), ""]
        rows = []
        g = self.abstract_guide(ref)
        for m in entries:
            target = (f"[{code(m.abstract_name)}](#{g.prefix}var-{m.abstract_name})"
                      if g is not None and m.abstract_name in g.variables else code(m.abstract_name))
            how = prose_text(m.prose, self.linker) if m.prose else code(" ".join(m.tla.split()))
            if m.implicit:
                how += " *(implicit: same name)*"
            reads = ", ".join(self.name_link("var", v) for v in m.impl_variables)
            rows.append([target, how, reads])
        out += table(["Simple-spec variable", "Computed from the detailed model as", "Reads"], rows) + [""]
        consts = [m for m in ref.mapping if m.kind == "constant"]
        if consts:
            same = [m.abstract_name for m in consts if m.implicit]
            other = [m for m in consts if not m.implicit]
            if same:
                out += ["Constants passed through unchanged: " + ", ".join(code(c) for c in same) + ".", ""]
            for m in other:
                out += [f"- Constant {code(m.abstract_name)} = " + (prose_text(m.prose, self.linker) if m.prose else code(m.tla))]
            if other:
                out.append("")
        srcs = [m for m in entries if not m.implicit and _IDENT.fullmatch(m.tla.strip()) and m.tla.strip() in self.defs]
        for m in srcs:
            out += self.show_tla(self.defs[m.tla.strip()].source, f"Show TLA+ of {code(m.tla.strip())}")
        return out

    def correspondence_block(self, ref) -> list[str]:
        out = ["### Which detailed steps perform which simple steps", ""]
        diagram = mermaid.correspondence_diagram(ref)
        if diagram is None:
            out += ["*Not computed yet: this needs a model-checker run of a setup that checks the claim.*", ""]
            return out
        out += ["Each detailed step either performs one step of the simple spec or has **no visible effect** "
                "on it (internal bookkeeping, messages in flight, ...). Numbers count transitions found while "
                "exploring every reachable state.", ""]
        out += [fence(diagram, "mermaid"), ""]
        return out

    def abstract_view(self, ref, trace: list):
        mod = None
        for name in ("tlaviz.review",):
            try:
                mod = __import__(name, fromlist=["abstract_trace"])
            except Exception:
                mod = None
        fn = getattr(mod, "abstract_trace", None) if mod else None
        if fn is None or self.report is None:
            return None
        try:
            return fn(self.report.spec_path, self.report.cfg_path, ref, trace)
        except Exception:
            return None

    def abstract_story(self, result: TLCResult) -> list[str]:
        """What the simple spec sees of a run (only for refinements whose claim is checked here)."""
        states = [s for s in result.trace if s.kind == "state"]
        out: list[str] = []
        for ref in self.refinements():
            if not any(c in self.cfg_properties for c in ref.claim_definitions):
                continue
            view = self.abstract_view(ref, states)
            if not view:
                continue
            impl_actions = {s.index: s.action for s in states if s.action}
            diagram = mermaid.abstract_story_diagram(view, impl_actions=impl_actions)
            if not diagram:
                continue
            visible = sum(1 for v in view[1:] if v.changed or v.abstract_action)
            out += [f"**What the simple spec {code(ref.abstract_module)} sees** — {visible} of "
                    f"{len(states) - 1} steps change its state; the rest are invisible to it. "
                    "Step numbers match the detailed picture below.", ""]
            out += [fence(diagram, "mermaid"), ""]
        return out

    # -- design visualization ---------------------------------------------------------
    def design(self):
        """The design model when it is worth a picture (participants or channels), else None."""
        d = self.design_raw()
        if d is None or not (d.channels or d.actors):
            return None  # just global variables: "How the pieces interact" already shows them
        return d

    def design_raw(self):
        if self._design is None:
            mod = _design_module()
            fn = getattr(mod, "design_model", None) if mod else None
            if fn is not None:
                try:
                    self._design = fn(self.spec)
                except Exception:  # never let the picture hide the rest of the guide
                    self._design = None
        return self._design

    def events_for(self, trace: list):
        mod = _design_module()
        fn = getattr(mod, "trace_events", None) if mod else None
        d = self.design_raw()
        if fn is None or d is None:
            return None
        try:
            return fn(self.spec, d, trace)
        except Exception:  # pragma: no cover
            return None

    def run_diagram(self, result: TLCResult) -> str | None:
        states = [s for s in result.trace if s.kind == "state"]
        if not states:
            return None
        events = self.events_for(states)
        if not events:
            return None
        back = next((s.back_to for s in result.trace if s.kind == "back_to_state"), None)
        return mermaid.sequence_diagram(self.design_raw(), events, back_to=back)

    def design_caption(self, d) -> list[str]:
        bullets = []
        channels = {c.variable for c in d.channels}
        for a in d.actors:
            owned = [p.variable for p in d.state if p.owner == a.name and p.variable not in channels]
            who = f"**{_plain(a.name)}**" + (f" ({_plain(', '.join(a.members))})" if a.members else "")
            steps = [r.action for r in d.actions if r.actor == a.name]
            text = who
            text += (" each keep " + ", ".join(self.name_link("var", v) for v in owned)) if owned else " keep no state of their own"
            if steps:
                text += "; their steps: " + ", ".join(self.name_link("action", s) for s in steps)
            bullets.append(text + ".")
        actor_names = {a.name for a in d.actors}
        shared = [p.variable for p in d.state if (p.owner is None or p.owner not in actor_names)
                  and p.variable not in channels and not p.is_channel]
        if shared:
            bullets.append("Shared (global) state: " + ", ".join(self.name_link("var", v) for v in shared) + ".")
        roles = {r.action: r for r in d.actions}
        for c in d.channels:
            parts = []
            loss = [a for a in dict.fromkeys(list(c.receivers) + list(c.removers))
                    if (a in roles and mermaid.is_loss_action(roles[a])) or (a not in roles and a not in c.receivers)]
            handled = [a for a in c.receivers if a not in loss]
            if c.senders:
                parts.append("sent by " + ", ".join(self.name_link("action", a) for a in c.senders))
            if handled:
                parts.append("handled by " + ", ".join(self.name_link("action", a) for a in handled))
            if loss:
                parts.append("can be lost or dropped via " + ", ".join(self.name_link("action", a) for a in loss))
            shape = f" — each message is {prose_text(c.message_shape, self.linker)}" if c.message_shape else ""
            bullets.append(f"Messages travel through {self.name_link('var', c.variable)}"
                           + (" (" + "; ".join(parts) + ")" if parts else "") + shape + ".")
        env = [r.action for r in d.actions if r.kind == "environment" and not mermaid.is_loss_action(r)]
        if env and d.actors:
            bullets.append("Steps not tied to a single participant (drawn from *Environment / network*): "
                           + ", ".join(self.name_link("action", a) for a in env) + ".")
        unchecked = [p.variable for p in d.state if not p.checked_by]
        if unchecked:
            bullets.append("⚠️ No rule checks: " + ", ".join(self.name_link("var", v) for v in unchecked)
                           + " (amber in the picture).")
        return [f"- {b}" for b in bullets] + [""]

    def has_design_section(self) -> bool:
        return (self.design() is not None or bool(self._tour is not None and self._tour.trace)
                or any(lc.nodes for lc in self._lifecycles))

    def design_section(self) -> list[str]:
        if not self.has_design_section():
            return []
        d = self.design()
        out = ['## <a id="design"></a>The design at a glance', ""]
        if d is not None:
            with self.quiet():
                out += self.design_picture(d)
        return out + self.design_runs()

    def design_picture(self, d) -> list[str]:
        out = ["Boxes are the kinds of participants (with the data each one keeps), cylinders are message "
                "channels, and arrows are the steps that move messages. Green data is checked by at least one "
                "rule; **amber data is not checked by any rule** (amber-bordered channels likewise). Dashed "
                "arrows to *lost* are messages the environment may drop.", ""]
        out += [fence(mermaid.design_diagram(d), "mermaid"), ""]
        out += self.design_caption(d)
        if d.notes:
            out += ["*What the picture could not determine:* " + " ".join(_plain(n) for n in d.notes), ""]
        return out

    def design_runs(self) -> list[str]:
        out: list[str] = []
        tour = self._tour
        if tour is not None and tour.trace:
            seq = self.run_diagram(tour)
            if seq:
                out += ['### <a id="typical-run"></a>A typical run', ""]
                out += ["A real behavior found by the model checker in which every step occurs at least once "
                        "(one of the shortest). Read it top to bottom.", ""]
                out += self.abstract_story(tour)
                out += [fence(seq, "mermaid"), ""]
                out += ["<details><summary>The same run in words</summary>", "",
                        self._numbered(narrate_trace(self.spec, tour)), "", "</details>", ""]
        lcs = [lc for lc in self._lifecycles if lc.nodes][:3]
        if lcs:
            out += ['### <a id="lifecycles"></a>How key values change over time', ""]
            out += ["Every value each expression takes in any reachable state, and which steps move it from one "
                    "value to another (exact: computed from all reachable states).", ""]
            for lc in lcs:
                out += [f"**{code(lc.expression)}**" + ("" if lc.complete else " *(incomplete)*"), ""]
                out += [fence(mermaid.lifecycle_diagram(lc), "mermaid"), ""]
        return out

    # -- liveness --------------------------------------------------------------
    def eventually(self) -> list[str]:
        out = ['## <a id="eventually"></a>What must eventually happen', ""]
        model = self.spec.model
        if not self.properties:
            out += alert("WARNING", [
                "**This model promises nothing about progress.** It only checks that bad things never happen. "
                "A system that does nothing at all — or gets stuck waiting forever — would pass every rule above. "
                "If your design requires that requests are eventually answered or work eventually finishes, "
                "this model does not check that."]) + [""]
        else:
            out += ["These are *liveness* promises: things that must happen eventually, not in every single state.", ""]
            for n in self.properties:
                d = self.defs[n]
                status = self.property_status(n)
                out += [f'### <a id="{self.prefix}def-{n}"></a>⏳ {code(n)} · over time — {self.short_status(status)}', ""]
                out += self.card_lines(d, self.checks_text(n))
                out += [status, ""]
                out += self.rest_of_doc(d)
                expl = self.explanation(n)
                if expl is not None:
                    out += ["**In plain English:**", "", self.prose(expl), ""]
                out += self.helper_terms(d)
                out += self.show_tla(d.source)
        out += self.fairness_block()
        if model is not None:
            if model.check_deadlock:
                out += ["🧱 The model checker also verifies that the system never gets completely stuck "
                        "(a state where no action is possible).", ""]
            else:
                out += ["⚠️ Stuck states are **not** checked (deadlock checking is turned off in this "
                        "setup).", ""]
        return out

    def property_status(self, name: str) -> str:
        if name not in self.cfg_properties:
            return "⚠️ **Never checked** — it is not listed in this setup"
        tlc = self.tlc
        if tlc is None:
            return "⏳ **Not checked yet** — the model checker has not been run"
        if tlc.status == "property_violated" and (tlc.violated in (None, name)):
            return "❌ **Broken** — see [What went wrong](#wrong)"
        if tlc.status == "ok":
            return "✅ **Holds** for every possible behavior within the sizes of this setup"
        return "⚠️ **Unknown** — the check stopped before this was established"

    # -- violation -------------------------------------------------------------
    def violation_trace(self) -> TLCResult | None:
        tlc = self.tlc
        if tlc and tlc.trace and tlc.status in ("invariant_violated", "property_violated", "deadlock"):
            return tlc
        return None

    def _numbered(self, story: list[Prose]) -> str:
        lines = []
        for i, p in enumerate(story, 1):
            lines.append(f"{i}. {prose_text(p, self.linker)}")
            for c in p.children:
                lines += ["   " + line for line in prose_to_markdown(c, linker=self.linker).splitlines()]
        return "\n".join(lines)

    def wrong(self) -> list[str]:
        tlc = self.violation_trace()
        if tlc is None:
            return []
        out = ['## <a id="wrong"></a>What went wrong', ""]
        out += ["The model checker found this sequence of events (one of the shortest possible):", ""]
        out += [self._numbered(narrate_trace(self.spec, tlc)), ""]
        out += self.legend()
        out += self.state_tables(tlc)
        out += self.abstract_story(tlc)
        seq = self.run_diagram(tlc)
        if seq:
            out += ["The same run as a picture (who sends what to whom; notes show each participant's own "
                    "changes):", "", fence(seq, "mermaid"), ""]
        if tlc.status == "invariant_violated":
            out += [f"**Now the rule {self.name_link('def', tlc.violated or '?')} is false.**", ""]
            expl = self.report.violation_explanation if self.report else []
            if expl:
                out += ["Which parts of the rule fail in this last state:", ""]
                for c in expl:
                    icon = {True: "✅ true", False: "❌ **false**", None: "❔ could not be evaluated"}[c.holds]
                    text = prose_text(c.prose, self.linker) if c.prose else code(" ".join(c.tla.split()))
                    out.append(f"- {icon}: {text}")
                out.append("")
        elif tlc.status == "property_violated":
            out += [f"**The promise {self.name_link('def', tlc.violated or '?')} is never fulfilled in this "
                    "behavior.**", ""]
        else:
            out += ["**In this state no action is possible: the system is stuck.**", ""]
        out += ["<details><summary>Show the raw states</summary>", ""]
        out += [fence("\n\n".join(s.raw.strip() for s in tlc.trace if s.raw.strip()) or "(not available)", "text")]
        out += ["", "</details>", ""]
        return out

    # -- limits ----------------------------------------------------------------
    def limits(self) -> list[str]:
        out = ['## <a id="limits"></a>What this check does not cover', ""]
        items = []
        if self.report is None or self.tlc is None:
            items.append("**Nothing has been model-checked yet.** The cards above describe what the model says, "
                         "not whether it is true.")
        if self.spec.model is not None and self.spec.model.constants:
            items.append("**Only the sizes of this setup are explored** (see [The things in the system](#things)). "
                         "A bug that needs more processes, messages or steps than that will not be found.")
        else:
            items.append("**Only the sizes written into the specification are explored** (for example the "
                         "number of processes). A bug that needs a bigger system will not be found.")
        unchecked = [n for n in self.invariants + self.type_invariants if n not in self.cfg_invariants]
        if unchecked:
            items.append("**Rules written but never checked:** " + ", ".join(self.name_link("def", n) for n in unchecked) + ".")
        if self.var_summaries:
            free = [v for v in self.variables
                    if not [c for c in self.var_summaries.get(v, VariableSummary(v)).constrained_by if c in self.invariants]]
            if free:
                items.append("**Data no rule checks:** " + ", ".join(self.name_link("var", v) for v in free)
                             + ". Wrong values here would go unnoticed.")
        if not self.properties:
            items.append("**No progress promises:** the check would pass even if nothing ever happened.")
        uncertain = [d.name for d in self.actions if d.uncertain]
        if uncertain:
            items.append("**Parts the tool could not fully analyse:** " + ", ".join(self.name_link("action", a) for a in uncertain)
                         + ". Read their TLA+ yourself.")
        items.append("**The model is not the code.** Even a fully checked model only shows the *design* is "
                     "consistent; whether your implementation follows it is a separate question.")
        out += [f"- {i}" for i in items] + [""]
        return out

    def all_findings(self) -> list[str]:
        out = ['## <a id="findings"></a>All findings', ""]
        if not self.findings:
            out += ["*No findings.*" if self.report or self._has_static() else
                    "*Automatic checks are not available in this installation.*", ""]
            return out
        for f in self.findings:
            out += [f'### <a id="{self.finding_anchor(f)}"></a>{_SEVERITY_ICON.get(f.severity, "")} {self.md(f.title)}', ""]
            if f.detail:
                out += [self.md(f.detail), ""]
            if f.subjects:
                out += ["About: " + ", ".join(self._subject_link(s) for s in f.subjects), ""]
        return out

    def _has_static(self) -> bool:
        try:
            import tlaviz.review_static  # noqa: F401
        except Exception:
            return False
        return True

    def _subject_link(self, name: str) -> str:
        if name in self.variables:
            return self.name_link("var", name)
        return self.name_link("def", name)

    def appendix(self) -> list[str]:
        out = ['## <a id="appendix"></a>Appendix', ""]
        if self.reference_link:
            out += [f"The complete technical reference (every definition with its TLA+, diagrams of the "
                    f"next-state relation and call graph) is in [{_plain(self.reference_link)}]({self.reference_link}).", ""]
        else:
            out += [f"For the complete technical reference run `tlaviz render {self.spec.root}.tla`.", ""]
        return out

    def render(self) -> str:
        # (section builder, narrative?) - narrative sections add a step's summary at its first mention
        sections = [(self.guarantees_section, True), (self.verdict, False), (self.trust_section, True),
                    (self.refinement_section, False), (self.design_section, True), (self.describes, False),
                    (self.always, False), (self.mutations_section, True), (self.happen, False),
                    (self.eventually, False), (self.proofs_section, True), (self.wrong, True),
                    (self.setup_sections, True), (self.limits, False), (self.all_findings, True)]
        body: list[str] = []
        for build, narrative in sections:
            self._mentioned = set()
            if narrative:
                with self.annotating():
                    body += build()
            else:
                body += build()
        terms = self.glossary_section()  # last: collects every definition referenced above
        parts = self.header(bool(terms)) + body + terms + self.appendix()
        text = "\n".join(parts)
        text = re.sub(r"\n{3,}", "\n\n", text)
        return text.strip("\n") + "\n"


def _tlc_of(rep) -> TLCResult | None:
    """The TLC result of a ReviewReport, a plain TLCResult, or None."""
    if rep is None:
        return None
    if isinstance(rep, TLCResult):
        return rep
    return getattr(rep, "tlc", None)


def _primary_report(spec: SpecIR, all_reports: dict) -> ReviewReport | None:
    """The reviewed setup's entry of ``all_reports`` as a ReviewReport (a plain TLCResult is
    wrapped, keeping the static findings so nothing the quick checks found is lost)."""
    cfg = _basename_of(spec.model.path) if spec.model is not None and spec.model.path else None
    entry = all_reports.get(cfg) if cfg else None
    if entry is None:
        return None
    if isinstance(entry, TLCResult):
        root = spec.root_module
        return ReviewReport(spec_path=root.path if root is not None and root.path else spec.root + ".tla",
                            cfg_path=spec.model.path, findings=_static_findings(spec), tlc=entry)
    return entry


def review_findings(spec: SpecIR, report: ReviewReport | None = None) -> list[Finding]:
    """The findings the guide shows: the report's, else the static (no TLC) ones; sorted."""
    findings = list(report.findings) if report else _static_findings(spec)
    return sorted(findings, key=lambda f: (_SEVERITY_ORDER.get(f.severity, 9), f.category, f.id))


def render_review_markdown(spec: SpecIR, report: ReviewReport | None = None, *,
                           reference_link: str | None = None, design=None, tour: TLCResult | None = None,
                           lifecycles: list | None = None, all_reports: dict | None = None,
                           guarantee_report=None) -> str:
    """The reviewer's guide for ``spec``; ``report`` adds model-checking facts.

    ``reference_link`` (e.g. ``"DieHard.md"``) links the full technical reference.
    ``design`` (a :class:`~tlaviz.review_types.DesignModel`) defaults to
    ``tlaviz.design.design_model(spec)``; ``tour`` (an example run in which every
    action occurs) and ``lifecycles`` default to ``report.tour`` / ``report.lifecycles``
    when the report has them.  ``all_reports`` (cfg file → ReviewReport, for every model of the
    spec) and ``guarantee_report`` (a precomputed GuaranteeReport) feed "What is guaranteed".
    ``all_reports`` values may also be plain ``TLCResult``s (a model check without the full
    review) or ``None`` (not run); the reviewed setup's entry is used when ``report`` is None.
    """
    if report is None and all_reports:
        report = _primary_report(spec, all_reports)
    g = _Guide(spec, report, reference_link)
    g._design = design
    g._tour = tour if tour is not None else getattr(report, "tour", None)
    g._lifecycles = list(lifecycles) if lifecycles is not None else list(getattr(report, "lifecycles", None) or [])
    g._all_reports = all_reports
    if guarantee_report is not None:
        g._guarantees = guarantee_report
    return g.render()


__all__ = [
    "render_review_markdown",
    "review_findings",
    "narrate_trace",
    "prose_to_markdown",
    "prose_text",
    "markup_to_markdown",
    "strip_markup",
]
