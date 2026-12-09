"""Render a :class:`~tlaviz.ir.SpecIR` (and optional TLC results) as GitHub-flavored Markdown.

Design rules
------------
* **Verbatim source.**  TLA+ shown in code blocks is the exact text from the
  file (optionally prettified to Unicode with ``unicode=True``).
* **Conservative wording.**  Variable effects are reported as "may modify";
  definitions whose analysis is ``uncertain`` carry an explicit warning.
* **Deterministic.**  Same input ⇒ byte-identical output: no timestamps, no
  absolute paths, every set-like list sorted, stable explicit anchors
  (``def-<Name>``, ``var-<name>``, ``const-<Name>``, ``sec-<section>``).
* **Safe Markdown.**  Table cells escape ``|`` (``\\/`` and ``|->`` would
  otherwise split cells); inline code uses a backtick fence longer than any
  backtick run in the text; fenced blocks likewise.
"""

from __future__ import annotations

import os
import re
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field

from tlaviz import mermaid
from tlaviz.ir import (
    ROLE_ACTION,
    ROLE_ACTION_CONSTRAINT,
    ROLE_ACTION_FRAGMENT,
    ROLE_ACTION_GROUP,
    ROLE_CONSTRAINT,
    ROLE_FAIRNESS,
    ROLE_INIT,
    ROLE_INVARIANT,
    ROLE_NEXT,
    ROLE_PROPERTY,
    ROLE_SPEC,
    ROLE_TYPE_INVARIANT,
    ROLE_VARS_TUPLE,
    ActionNode,
    Definition,
    Diagnostic,
    Level,
    SpecIR,
    StateMachine,
)
from tlaviz.friendly import LEGEND as VALUE_LEGEND
from tlaviz.friendly import friendly_type, friendly_value
from tlaviz.pretty import prettify
from tlaviz.results import StateGraph, TLCResult

# ---------------------------------------------------------------------------
# Markdown primitives
# ---------------------------------------------------------------------------

ICON_MODIFIES = "✏️"
ICON_READS = "👁"
ICON_UNCHANGED = "="
ICON_WARN = "⚠️"


def code(text: str) -> str:
    """Inline code span that is safe for any content (backticks, leading spaces...)."""
    text = " ".join(str(text).split("\n"))
    longest = max((len(m) for m in re.findall(r"`+", text)), default=0)
    ticks = "`" * (longest + 1)
    if text.startswith("`") or text.endswith("`") or (text.startswith(" ") and text.endswith(" ") and text.strip()):
        text = f" {text} "
    if not text:
        return "` `"
    return f"{ticks}{text}{ticks}"


def cell(text: str) -> str:
    """Make ``text`` (already Markdown) safe inside a GFM table cell."""
    return text.replace("\\|", "\x00").replace("|", "\\|").replace("\x00", "\\|").replace("\r", "").replace("\n", "<br>")


def fence(source: str, lang: str = "tla") -> str:
    """Fenced code block whose fence cannot collide with the content."""
    longest = max((len(m) for m in re.findall(r"`{3,}", source)), default=0)
    ticks = "`" * max(3, longest + 1)
    body = source.rstrip("\n")
    return f"{ticks}{lang}\n{body}\n{ticks}"


_LINE_START_SPECIAL = re.compile(r"^(\s{0,3})([#>=+]|-(?=\s|-|$)|\d+[.)](?=\s))")
_THEMATIC = re.compile(r"^\s{0,3}([-=*_])(\s*\1){2,}\s*$")


def prose_lines(text: str) -> list[str]:
    """Plain comment text → Markdown lines that render literally (no accidental headings/HTML)."""
    out = []
    for line in text.replace("\r", "").split("\n"):
        line = line.rstrip().replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
        if _THEMATIC.match(line):
            line = "\\" + line.lstrip()
        else:
            line = _LINE_START_SPECIAL.sub(lambda m: m.group(1) + "\\" + m.group(2), line)
        out.append(line)
    while out and not out[0].strip():
        out.pop(0)
    while out and not out[-1].strip():
        out.pop()
    return out


_DOC_LIST_ITEM = re.compile(r"^([-*•]|\d+[.)])\s+(.*)$")


def doc_markdown_lines(text: str, render: Callable[[str], str] | None = None) -> list[str]:
    """A doc comment as Markdown lines that keep its structure.

    Lines starting with ``- ``, ``* ``, ``• `` or ``N.`` / ``N)`` become list items (with the
    blank line Markdown needs before a list); an indented line right after an item continues
    it; other line breaks inside a paragraph become spaces; blank lines separate paragraphs.
    ``render`` turns a piece of plain text into inline Markdown (default: escape it literally).
    """
    render = render or _escape_doc_text
    blocks: list[list] = []  # ["p", text] | ["li", marker, text] | ["blank"]
    for raw in text.replace("\r", "").split("\n"):
        stripped = raw.strip()
        if not stripped:
            blocks.append(["blank"])
            continue
        if _THEMATIC.match(stripped):  # a separator line stands alone
            blocks += [["p", stripped], ["blank"]]
            continue
        m = _DOC_LIST_ITEM.match(stripped)
        if m:
            marker = m.group(1)
            marker = (marker[:-1] + ".") if marker[0].isdigit() else "-"
            blocks.append(["li", marker, m.group(2)])
        elif blocks and blocks[-1][0] == "li" and raw[:1] in (" ", "\t"):
            blocks[-1][2] += " " + stripped
        elif blocks and blocks[-1][0] == "p":
            blocks[-1][1] += " " + stripped
        else:
            blocks.append(["p", stripped])
    out: list[str] = []
    prev = None
    for b in blocks:
        if b[0] == "blank":
            prev = "blank"
            continue
        if out and (b[0] != "li" or prev != "li"):
            out.append("")  # paragraphs apart; a list starts after a blank line
        if b[0] == "li":
            out.append(f"{b[1]} {render(b[2])}")
        else:
            out.append(render(b[1]))
        prev = b[0]
    return out


def _escape_doc_text(text: str) -> str:
    """Plain comment text rendered literally (no accidental headings, HTML or emphasis lists)."""
    lines = prose_lines(text)
    return " ".join(lines) if lines else ""


def prose_inline(text: str) -> str:
    """Comment text collapsed to one line (for table cells)."""
    return " ".join(" ".join(prose_lines(text)).split())


def blockquote(lines: Iterable[str]) -> list[str]:
    flat = [part for line in lines for part in line.split("\n")]
    return [("> " + line) if line.strip() else ">" for line in flat]


def alert(kind: str, lines: Iterable[str]) -> list[str]:
    """GitHub alert block (``> [!NOTE]`` ...)."""
    return [f"> [!{kind}]"] + blockquote(lines)


def table(header: list[str], rows: list[list[str]], align: list[str] | None = None) -> list[str]:
    if not rows:
        return []
    align = align or ["---"] * len(header)
    out = ["| " + " | ".join(cell(h) for h in header) + " |", "|" + "|".join(align) + "|"]
    for r in rows:
        out.append("| " + " | ".join(cell(c) for c in r) + " |")
    return out


def mermaid_block(src: str | None) -> list[str]:
    if not src:
        return []
    return [fence(src, "mermaid")]


def _basename(path: str | None) -> str | None:
    if not path:
        return None
    return os.path.basename(path.replace("\\", "/"))


def _join(items: list[str], empty: str = "—") -> str:
    return ", ".join(items) if items else empty


# ---------------------------------------------------------------------------
# Rendering context (links, symbol tables)
# ---------------------------------------------------------------------------

CAT_ACTION = "action"
CAT_BEHAVIOR = "behavior"
CAT_INVARIANT = "invariant"
CAT_PROPERTY = "property"
CAT_CONSTRAINT = "constraint"
CAT_HELPER = "helper"


def category(d: Definition) -> str:
    roles = set(d.roles)
    if roles & {ROLE_ACTION, ROLE_ACTION_GROUP, ROLE_ACTION_FRAGMENT}:
        return CAT_ACTION
    if roles & {ROLE_INIT, ROLE_NEXT, ROLE_SPEC, ROLE_FAIRNESS}:
        return CAT_BEHAVIOR
    if roles & {ROLE_INVARIANT, ROLE_TYPE_INVARIANT}:
        return CAT_INVARIANT
    if ROLE_PROPERTY in roles:
        return CAT_PROPERTY
    if roles & {ROLE_CONSTRAINT, ROLE_ACTION_CONSTRAINT}:
        return CAT_CONSTRAINT
    return CAT_HELPER


ROLE_LABELS = {
    ROLE_INIT: "initial predicate",
    ROLE_NEXT: "next-state relation",
    ROLE_SPEC: "behavior spec",
    ROLE_INVARIANT: "invariant",
    ROLE_TYPE_INVARIANT: "type invariant",
    ROLE_PROPERTY: "temporal property",
    ROLE_FAIRNESS: "fairness",
    ROLE_CONSTRAINT: "state constraint",
    ROLE_ACTION_CONSTRAINT: "action constraint",
    ROLE_ACTION: "action",
    ROLE_ACTION_GROUP: "action group",
    ROLE_ACTION_FRAGMENT: "action fragment",
    ROLE_VARS_TUPLE: "variables tuple",
    "helper": "helper",
}

LEVEL_LABELS = {
    Level.CONSTANT: "constant-level",
    Level.STATE: "state-level",
    Level.ACTION: "action-level",
    Level.TEMPORAL: "temporal",
}


@dataclass
class _Ctx:
    spec: SpecIR
    unicode: bool = False
    page: str = ""  # current output page ("" = single document)
    anchor_page: dict[str, str] = field(default_factory=dict)
    defs: list[tuple[str, Definition]] = field(default_factory=list)  # (module, def) in display order
    def_anchor: dict[tuple[str, str], str] = field(default_factory=dict)
    by_name: dict[str, list[tuple[str, Definition]]] = field(default_factory=dict)
    variables: list[str] = field(default_factory=list)
    var_module: dict[str, str] = field(default_factory=dict)
    constants: list[str] = field(default_factory=list)
    called_by: dict[tuple[str, str], list[tuple[str, str]]] = field(default_factory=dict)

    # -- links --------------------------------------------------------------
    def href(self, anchor: str) -> str:
        page = self.anchor_page.get(anchor, self.page)
        return f"#{anchor}" if page == self.page else f"{page}#{anchor}"

    def link(self, label: str, anchor: str) -> str:
        return f"[{label}]({self.href(anchor)})"

    def resolve(self, name: str, module: str | None = None) -> tuple[str, Definition] | None:
        cands = self.by_name.get(name)
        if not cands:
            return None
        if module is not None:
            for c in cands:
                if c[0] == module:
                    return c
        return cands[0]

    def def_link(self, name: str, module: str | None = None, *, text: str | None = None) -> str:
        target = self.resolve(name, module)
        label = code(text if text is not None else name)
        if target is None:
            return label
        return self.link(label, self.def_anchor[(target[0], target[1].name)])

    def var_link(self, name: str) -> str:
        if name in self.var_module:
            return self.link(code(name), f"var-{name}")
        return code(name)

    def const_link(self, name: str) -> str:
        if name in self.constants:
            return self.link(code(name), f"const-{name}")
        return self.def_link(name)

    def src(self, text: str) -> str:
        return prettify(text) if self.unicode else text


def _module_order(spec: SpecIR) -> list[str]:
    return mermaid._module_order(spec)


def _build_ctx(spec: SpecIR, unicode: bool) -> _Ctx:
    ctx = _Ctx(spec=spec, unicode=unicode)
    for mod in _module_order(spec):
        m = spec.modules[mod]
        for d in m.definitions:
            ctx.defs.append((mod, d))
            ctx.by_name.setdefault(d.name, []).append((mod, d))
        for v in m.variables:
            if v.name not in ctx.var_module:
                ctx.variables.append(v.name)
                ctx.var_module[v.name] = mod
        for c in m.constants:
            if c.name not in ctx.constants:
                ctx.constants.append(c.name)
    used: set[str] = set()
    for mod, d in ctx.defs:
        anchor = f"def-{d.name}"
        if anchor in used:
            anchor = f"def-{mod}-{d.name}"
        n = 2
        base = anchor
        while anchor in used:
            anchor = f"{base}-{n}"
            n += 1
        used.add(anchor)
        ctx.def_anchor[(mod, d.name)] = anchor
    for mod, d in ctx.defs:
        for callee in d.calls:
            t = ctx.resolve(callee, mod)
            if t is not None and (t[0], t[1].name) != (mod, d.name):
                lst = ctx.called_by.setdefault((t[0], t[1].name), [])
                if (mod, d.name) not in lst:
                    lst.append((mod, d.name))
    return ctx


def _loc_text(d_loc_file: str, line: int) -> str:
    f = _basename(d_loc_file) or d_loc_file
    if not f.endswith(".tla"):
        f += ".tla"
    return f"{f}:{line}"


# ---------------------------------------------------------------------------
# Sections
# ---------------------------------------------------------------------------

Section = Callable[[_Ctx], list[str]]


def _actions(ctx: _Ctx, kind: str | None = mermaid.ACTION_STEP) -> list[tuple[str, Definition]]:
    """Action definitions of one kind (an action role; None = all kinds)."""
    seen: set[str] = set()
    out = []
    for mod, d in ctx.defs:
        if category(d) == CAT_ACTION and d.name not in seen:
            seen.add(d.name)
            if kind is None or mermaid.action_kind(d) == kind:
                out.append((mod, d))
    return out


def _sec_header(ctx: _Ctx) -> list[str]:
    spec = ctx.spec
    root = spec.root_module
    out = [f"# Module {code(spec.root)}", ""]
    src = [code(spec.root + ".tla")]
    if spec.model and spec.model.path:
        src.append("model " + code(_basename(spec.model.path) or ""))
    out += [f"*Generated by tlaviz from {' with '.join(src)}. Source excerpts are verbatim; "
            "variable effects come from a conservative static analysis of the SANY-resolved spec.*", ""]
    if root and root.doc:
        out += blockquote(doc_markdown_lines(root.doc)) + [""]
    return out


def _sec_toc(ctx: _Ctx, entries: list[tuple[str, str]]) -> list[str]:
    if not entries:
        return []
    out = ["**Contents:** " + " · ".join(ctx.link(title, anchor) for title, anchor in entries), ""]
    return out


def _sec_glance(ctx: _Ctx) -> list[str]:
    spec = ctx.spec
    root = spec.root_module
    actions = _actions(ctx)
    invariants = [d for _, d in ctx.defs if ROLE_INVARIANT in d.roles or ROLE_TYPE_INVARIANT in d.roles]
    properties = [d for _, d in ctx.defs if ROLE_PROPERTY in d.roles]
    rows: list[list[str]] = []
    rows.append(["Module", code(spec.root)])
    user_mods = [m for m in _module_order(spec) if m != spec.root]
    if user_mods:
        rows.append(["Other user modules", _join([code(m) for m in user_mods])])
    other_systems = mermaid.instanced_modules(spec)
    if other_systems:
        rows.append(["Used through INSTANCE", _join([code(m) for m in other_systems])
                     + " *(separate specs: their variables and rules are not part of this model)*"])
    if spec.standard_modules:
        rows.append(["Standard modules", _join([code(m) for m in sorted(spec.standard_modules)])])
    rows.append(["Constants", str(len(ctx.constants)) + (": " + _join([ctx.const_link(c) for c in ctx.constants]) if ctx.constants else "")])
    rows.append(["State variables", str(len(ctx.variables)) + (": " + _join([ctx.var_link(v) for v in ctx.variables]) if ctx.variables else "")])
    rows.append(["Actions", str(len(actions)) + (": " + _join([ctx.def_link(d.name, m) for m, d in actions]) if actions else "")])
    groups = _actions(ctx, mermaid.ACTION_GROUP)
    if groups:
        rows.append(["Action groups", _join([ctx.def_link(d.name, m) for m, d in groups])
                     + " *(decomposed into the actions above)*"])
    fragments = _actions(ctx, mermaid.ACTION_FRAGMENT)
    if fragments:
        rows.append(["Action fragments", _join([ctx.def_link(d.name, m) for m, d in fragments])
                     + " *(used inside actions)*"])
    if invariants:
        rows.append(["Invariants", str(len(invariants)) + ": " + _join([ctx.def_link(d.name) for d in invariants])])
    if properties:
        rows.append(["Temporal properties", str(len(properties)) + ": " + _join([ctx.def_link(d.name) for d in properties])])
    rows.append(["Definitions", str(len(ctx.defs))])
    if root and root.pluscal:
        pc = root.pluscal
        rows.append(["PlusCal", f"{'fair ' if pc.fair else ''}algorithm {code(pc.algorithm)}" + (" (translated)" if pc.translated else " (**not translated**)")])
    if spec.state_machines:
        rows.append(["Control-state machines", _join([ctx.link(code(sm.variable), f"sm-{sm.variable}") for sm in spec.state_machines])])
    errors = [d for d in spec.diagnostics if d.severity == "error"]
    if spec.ok:
        rows.append(["SANY", "✅ parsed and semantically checked"])
    else:
        rows.append(["SANY", f"❌ {len(errors)} error(s) — see {ctx.link('Diagnostics', 'sec-diagnostics')}"])
    if spec.model is not None:
        rows.append(["Model", ctx.link("configured", "sec-model") + (f" ({code(_basename(spec.model.path) or '')})" if spec.model.path else "")])
    return ["## <a id=\"sec-glance\"></a>At a glance", ""] + table(["", ""], rows) + [""]


def _diag_line(d: Diagnostic) -> str:
    where = _basename(d.file) or ""
    if d.line is not None:
        where += f":{d.line}" + (f":{d.col}" if d.col is not None else "")
    head = f"**{d.source.upper()} {d.severity}**" + (f" at {code(where)}" if where else "")
    return head


def _sec_diagnostics(ctx: _Ctx) -> list[str]:
    diags = ctx.spec.diagnostics
    if not diags:
        return []
    out = ["## <a id=\"sec-diagnostics\"></a>Diagnostics", ""]
    kinds = {"error": "CAUTION", "warning": "WARNING"}
    for d in diags:
        out += alert(kinds.get(d.severity, "NOTE"), [_diag_line(d), ""] + [fence(d.message, "text")])
        out.append("")
    if not ctx.spec.ok:
        out += ["Because SANY reported errors, the analysis below may be incomplete.", ""]
    return out


def _sec_model(ctx: _Ctx) -> list[str]:
    model = ctx.spec.model
    if model is None:
        return []
    out = ["## <a id=\"sec-model\"></a>Model configuration", ""]
    if model.path:
        out += [f"From {code(_basename(model.path) or '')}.", ""]
    rows: list[list[str]] = []
    if model.specification:
        rows.append(["SPECIFICATION", ctx.def_link(model.specification)])
    if model.init:
        rows.append(["INIT", ctx.def_link(model.init)])
    if model.next:
        rows.append(["NEXT", ctx.def_link(model.next)])
    if model.invariants:
        rows.append(["INVARIANT", _join([ctx.def_link(n) for n in model.invariants])])
    if model.properties:
        rows.append(["PROPERTY", _join([ctx.def_link(n) for n in model.properties])])
    if model.constraints:
        rows.append(["CONSTRAINT", _join([ctx.def_link(n) for n in model.constraints])])
    if model.action_constraints:
        rows.append(["ACTION_CONSTRAINT", _join([ctx.def_link(n) for n in model.action_constraints])])
    if model.symmetry:
        rows.append(["SYMMETRY", ctx.def_link(model.symmetry)])
    if model.view:
        rows.append(["VIEW", ctx.def_link(model.view)])
    if model.alias:
        rows.append(["ALIAS", ctx.def_link(model.alias)])
    if model.postcondition:
        rows.append(["POSTCONDITION", ctx.def_link(model.postcondition)])
    rows.append(["CHECK_DEADLOCK", "✅ yes" if model.check_deadlock else "❌ no (deadlock is not reported)"])
    out += table(["Setting", "Value"], rows) + [""]
    crow: list[list[str]] = []
    for name in sorted(set(model.constants) | set(model.overrides)):
        if name in model.constants:
            val = model.constants[name]
            kind = "model value" if name in model.model_values or val == name else "value"
            crow.append([ctx.const_link(name), "=", code(val), kind])
        if name in model.overrides:
            crow.append([ctx.const_link(name), "<-", ctx.def_link(model.overrides[name]), "replaced by definition"])
    if crow:
        out += ["**Constant assignments**", ""]
        out += table(["Constant", "", "Value", "Kind"], crow, [":---", ":---:", ":---", ":---"]) + [""]
    extra_mv = [mv for mv in model.model_values if mv not in model.constants]
    if extra_mv:
        out += ["Model values: " + _join([code(v) for v in sorted(extra_mv)]), ""]
    return out


def _sec_modules(ctx: _Ctx) -> list[str]:
    src = mermaid.module_graph(ctx.spec)
    if not src:
        return []
    out = ["## <a id=\"sec-modules\"></a>Module structure", ""]
    caption = "Solid arrows are `EXTENDS`, dashed arrows `INSTANCE`; grey dashed boxes are standard modules."
    if "behaves like (claim" in src:
        caption += (" A thick purple **behaves like** arrow is a refinement claim: every behavior of the module at "
                    "its tail, seen through the mapping, must be one the simpler spec at its head allows. It only "
                    "goes one way - the simpler spec may allow more - and it holds only where the named claim is "
                    "checked or proved.")
    out += [caption, ""]
    out += mermaid_block(src) + [""]
    instances = [(m, i) for m in _module_order(ctx.spec) for i in ctx.spec.modules[m].instances]
    if instances:
        rows = []
        for m, inst in instances:
            subs = _join([f"{code(k)} ← {code(v)}" for k, v in sorted(inst.substitutions.items())])
            rows.append([code(m), code(inst.name or "(unnamed)"), code(inst.module), subs, ("LOCAL" if inst.local else "")])
        out += table(["In module", "Name", "Instance of", "Substitutions", ""], rows) + [""]
    return out


def _effects(ctx: _Ctx):
    """variable -> (modified_by, read_by, unchanged_by) lists of action (module, def)."""
    mods: dict[str, list] = {v: [] for v in ctx.variables}
    reads: dict[str, list] = {v: [] for v in ctx.variables}
    unch: dict[str, list] = {v: [] for v in ctx.variables}
    for m, d in _actions(ctx):
        for v in d.vars_primed:
            mods.setdefault(v, []).append((m, d))
        for v in d.vars_read:
            reads.setdefault(v, []).append((m, d))
        for v in d.vars_unchanged:
            unch.setdefault(v, []).append((m, d))
    return mods, reads, unch


def _sec_variables(ctx: _Ctx) -> list[str]:
    if not ctx.variables:
        return []
    mods, reads, _unch = _effects(ctx)
    have_actions = bool(_actions(ctx))
    out = ["## <a id=\"sec-variables\"></a>State variables", ""]
    rows = []
    vdocs = {}
    for mod in _module_order(ctx.spec):
        for v in ctx.spec.modules[mod].variables:
            vdocs.setdefault(v.name, v)
    for name in ctx.variables:
        v = vdocs[name]
        doc = prose_inline(v.doc) if v.doc else ""
        row = [f'<a id="var-{name}"></a>{code(name)}', doc]
        if have_actions:
            mb = _join([ctx.def_link(d.name, m) for m, d in mods.get(name, [])], f"{ICON_WARN} no action")
            rb = _join([ctx.def_link(d.name, m) for m, d in reads.get(name, [])])
            row += [mb, rb]
        rows.append(row)
    header = ["Variable", "Description"] + ([f"{ICON_MODIFIES} May be modified by", f"{ICON_READS} Read by"] if have_actions else [])
    out += table(header, rows) + [""]
    if have_actions and any(not mods.get(v) for v in ctx.variables):
        out += [f"{ICON_WARN} *no action* = no action of the next-state relation primes this variable directly "
                "(it may still be constrained by the context the action is used in).", ""]
    return out


def _sec_constants(ctx: _Ctx) -> list[str]:
    consts = [(m, c) for m in _module_order(ctx.spec) for c in ctx.spec.modules[m].constants]
    if not consts:
        return []
    model = ctx.spec.model
    out = ["## <a id=\"sec-constants\"></a>Constants", ""]
    rows = []
    seen = set()
    for m, c in consts:
        if c.name in seen:
            continue
        seen.add(c.name)
        sig = c.name + ("(" + ", ".join(["_"] * c.arity) + ")" if c.arity else "")
        val = ""
        if model is not None:
            if c.name in model.constants:
                val = code(model.constants[c.name])
            elif c.name in model.overrides:
                val = "← " + ctx.def_link(model.overrides[c.name])
            else:
                val = "*not assigned*"
        row = [f'<a id="const-{c.name}"></a>{code(sig)}', prose_inline(c.doc) if c.doc else ""]
        if model is not None:
            row.append(val)
        if len(ctx.spec.modules) > 1:
            row.append(code(m))
        rows.append(row)
    header = ["Constant", "Description"] + (["Model value"] if model is not None else []) + (["Module"] if len(ctx.spec.modules) > 1 else [])
    out += table(header, rows) + [""]
    return out


def _badges(ctx: _Ctx, mod: str, d: Definition) -> str:
    parts = []
    roles = [r for r in d.roles if r in ROLE_LABELS]
    for r in roles:
        parts.append(f"`{ROLE_LABELS[r]}`")
    parts.append(f"`{LEVEL_LABELS.get(d.level, str(d.level))}`")
    if d.is_function:
        parts.append("`function`")
    if d.recursive:
        parts.append("`RECURSIVE`")
    if d.local:
        parts.append("`LOCAL`")
    if d.uncertain:
        parts.append(f"{ICON_WARN} analysis uncertain")
    parts.append(f"📍 {code(_loc_text(d.loc.file, d.loc.line))}")
    return " · ".join(parts)


def _effect_rows(ctx: _Ctx, d: Definition) -> list[list[str]]:
    rows = []
    if d.vars_primed:
        rows.append([f"{ICON_MODIFIES} **May modify**", _join([ctx.var_link(v) for v in d.vars_primed])])
    if d.vars_read:
        label = "🎯 **Constrains**" if ROLE_INIT in d.roles else f"{ICON_READS} **Reads**"
        rows.append([label, _join([ctx.var_link(v) for v in d.vars_read])])
    if d.vars_unchanged:
        rows.append([f"{ICON_UNCHANGED} **Unchanged**", _join([ctx.var_link(v) for v in d.vars_unchanged])])
    if ctx.variables and category(d) == CAT_ACTION and mermaid.action_kind(d) == mermaid.ACTION_STEP:
        mentioned = set(d.vars_primed) | set(d.vars_unchanged)
        rest = [v for v in ctx.variables if v not in mentioned]
        if rest:
            rows.append(["· **Not mentioned**", _join([ctx.var_link(v) for v in rest])])
    return rows


def signature(d: Definition) -> str:
    return mermaid._signature(d)


def _def_card(ctx: _Ctx, mod: str, d: Definition, level: int = 3) -> list[str]:
    anchor = ctx.def_anchor[(mod, d.name)]
    icon = {CAT_ACTION: "⚡ ", CAT_INVARIANT: "🛡️ ", CAT_PROPERTY: "⏳ ", CAT_BEHAVIOR: "▶️ "}.get(category(d), "")
    title = f'{"#" * level} <a id="{anchor}"></a>{icon}{code(signature(d))}'
    if len(ctx.spec.modules) > 1 and mod != ctx.spec.root:
        title += f" <sub>in {code(mod)}</sub>"
    out = [title, "", _badges(ctx, mod, d), ""]
    if d.doc:
        out += blockquote(doc_markdown_lines(d.doc)) + [""]
    if d.uncertain:
        out += alert("WARNING", ["The analyzer could not fully resolve how this definition uses variables "
                                 "(for example a prime inside a higher-order operator argument or an "
                                 "unexpanded `INSTANCE`). The variable lists below may be incomplete."]) + [""]
    if d.level >= Level.STATE or d.vars_read or d.vars_primed:
        rows = _effect_rows(ctx, d)
        if rows:
            out += table(["", "Variables"], rows) + [""]
    links = []
    if d.calls:
        links.append("**Uses:** " + _join([ctx.def_link(c, mod) for c in d.calls]))
    callers = ctx.called_by.get((mod, d.name), [])
    if callers:
        links.append("**Used by:** " + _join([ctx.def_link(n, m) for m, n in sorted(callers, key=lambda x: (x[1], x[0]))]))
    if links:
        out += ["  \n".join(links), ""]
    if d.source:
        out += [fence(ctx.src(d.source)), ""]
    return out


def _sec_behavior(ctx: _Ctx) -> list[str]:
    defs = [(m, d) for m, d in ctx.defs if category(d) == CAT_BEHAVIOR]
    if not defs:
        return []
    order = {ROLE_SPEC: 0, ROLE_INIT: 1, ROLE_NEXT: 2, ROLE_FAIRNESS: 3}

    def key(md):
        m, d = md
        return min((order[r] for r in d.roles if r in order), default=9)

    out = ["## <a id=\"sec-behavior\"></a>Behavior: initial state, next-state relation and spec", ""]
    out += ["A behavior starts in a state satisfying the initial predicate and then takes steps of the "
            "next-state relation; the behavior spec combines them (plus fairness).", ""]
    for m, d in sorted(defs, key=key):
        out += _def_card(ctx, m, d)
    return out


def _tree_text(node: ActionNode) -> str:
    return " ".join(node.text.split())


def _bounds_md(text: str) -> str:
    parsed = mermaid.plain_bounds(text)
    if parsed is None:
        return "pick values: " + code(text)
    def from_(s: str) -> str:
        words = mermaid.plain_set(s)
        if words == " ".join(s.split()):
            return code(s)
        return re.sub(r"[A-Za-z_][A-Za-z0-9_]*", lambda m: m.group(0) if m.group(0) in ("or", "and", "both", "except", "the", "numbers", "to", "ones", "in") else code(m.group(0)), words)
    return "pick any " + " and ".join(", ".join(code(n) for n in names) + " from " + from_(s) for names, s in parsed)


def _sec_next_tree(ctx: _Ctx) -> list[str]:
    root = ctx.spec.next_tree
    if root is None:
        return []
    out = ["## <a id=\"sec-next\"></a>Next-state relation", ""]
    out += ["How the next-state relation decomposes into alternatives. Each step of the system takes "
            "**one** branch of each \"one of these happens\" point, picks a value at each "
            "\"pick any\" point, and performs an action (highlighted).", ""]
    out += mermaid_block(mermaid.next_tree(ctx.spec)) + [""]
    action_names = {d.name for _, d in _actions(ctx, None) if mermaid.action_kind(d) != mermaid.ACTION_GROUP}
    lines: list[str] = []
    budget = [400]

    def walk(node: ActionNode, depth: int) -> None:
        if budget[0] <= 0:
            return
        budget[0] -= 1
        pad = "  " * depth
        warn = f" {ICON_WARN} *uncertain*" if node.uncertain else ""
        if node.kind == "or":
            lines.append(f"{pad}- **one of these happens**{warn}")
        elif node.kind == "and":
            lines.append(f"{pad}- **all of these together**{warn}")
        elif node.kind == "exists":
            lines.append(f"{pad}- {_bounds_md(ctx.src(node.bounds or node.text))}{warn}")
        elif node.kind == "call":
            name = node.name or node.text
            text = name + ("(" + ", ".join(node.args) + ")" if node.args else "")
            link = ctx.def_link(name, text=text)
            lines.append(f"{pad}- {'⚡ **' + link + '**' if name in action_names else link}{warn}")
        else:
            lines.append(f"{pad}- {code(ctx.src(_tree_text(node)))}{warn}")
        if node.kind != "call" or mermaid._has_structure(node):
            for c in node.children:
                walk(c, depth + 1)

    walk(root, 0)
    if budget[0] <= 0:
        lines.append("- … *(truncated)*")
    out += ["<details><summary>Outline (text)</summary>", ""] + lines + ["", "</details>", ""]
    return out


def _sec_matrix(ctx: _Ctx) -> list[str]:
    actions = _actions(ctx)
    if not actions or not ctx.variables:
        return []
    out = ["## <a id=\"sec-matrix\"></a>Actions × variables", ""]
    out += [f"{ICON_MODIFIES} may modify (primed) · {ICON_READS} reads only · `{ICON_UNCHANGED}` explicitly "
            "`UNCHANGED` · blank = not mentioned by the action itself (it may be fixed by the context the "
            f"action is used in, e.g. `A /\\ UNCHANGED v` in Next) · {ICON_WARN} = analysis uncertain.", ""]
    header = ["Action"] + [code(v) for v in ctx.variables]
    rows = []
    for m, d in actions:
        name = ctx.def_link(d.name, m) + (f" {ICON_WARN}" if d.uncertain else "")
        row = [name]
        for v in ctx.variables:
            if v in d.vars_primed:
                row.append(ICON_MODIFIES)
            elif v in d.vars_unchanged:
                row.append(ICON_UNCHANGED)
            elif v in d.vars_read:
                row.append(ICON_READS)
            else:
                row.append("")
        rows.append(row)
    out += table(header, rows, [":---"] + [":---:"] * len(ctx.variables)) + [""]
    graph = mermaid.action_variable_graph(ctx.spec)
    if graph:
        any_reads = any(v not in d.vars_primed for _, d in actions for v in d.vars_read)
        drawn_reads = " -.- " in graph
        note = ""
        if drawn_reads:
            note = "; thin grey lines: the action only reads it"
        elif any_reads:
            note = " (read-only edges omitted to keep the diagram readable; see the matrix)"
        out += ["**Who writes what** — solid arrows: the action may modify the variable" + note
                + ". Variables an action leaves unchanged or does not mention are not connected to it.", ""]
        out += mermaid_block(graph) + [""]
    return out


def _sec_state_machines(ctx: _Ctx) -> list[str]:
    sms = ctx.spec.state_machines
    if not sms:
        return []
    out = ["## <a id=\"sec-state-machines\"></a>Control-state machines", ""]
    out += ["Detected from actions guarded by `v = \"A\"` (or `v[self] = \"A\"`) that set `v' = \"B\"`. "
            "Arrows are labelled with the actions that make the transition.", ""]
    for sm in sms:
        out += _state_machine_block(ctx, sm)
    return out


def _state_machine_block(ctx: _Ctx, sm: StateMachine) -> list[str]:
    out = [f'### <a id="sm-{sm.variable}"></a>{code(sm.variable)}' + (" (per process)" if sm.indexed else ""), ""]
    if not sm.complete:
        acts = _join([ctx.def_link(a) for a in sm.unresolved_actions], "some actions")
        out += alert("WARNING", [f"Incomplete: how {acts} change(s) {code(sm.variable)} could not be "
                                 "resolved to literal states, so transitions may be missing."]) + [""]
    out += mermaid_block(mermaid.state_machine(sm)) + [""]
    rows = []
    for t in sm.transitions:
        rows.append([code(t.source), code(t.target), ctx.def_link(t.action)])
    if rows:
        out += ["<details><summary>Transitions table</summary>", ""]
        out += table(["From", "To", "Action"], rows) + ["", "</details>", ""]
    return out


def _sec_actions(ctx: _Ctx) -> list[str]:
    actions = _actions(ctx)
    groups = _actions(ctx, mermaid.ACTION_GROUP)
    fragments = _actions(ctx, mermaid.ACTION_FRAGMENT)
    if not (actions or groups or fragments):
        return []
    out = ["## <a id=\"sec-actions\"></a>Actions", ""]
    out += ["The steps of the next-state relation. *May modify* lists variables that are primed "
            "in the action (on at least one path); *Unchanged* lists variables asserted `UNCHANGED` on "
            "every path; *Not mentioned* variables are constrained only by the context the action is used in.", ""]
    for m, d in actions:
        out += _def_card(ctx, m, d)
    if groups:
        out += ["### Action groups", "",
                "Branches of the next-state relation that are themselves decomposed into the actions above "
                "(for example all steps of one process). Their variable effects combine those of their parts.", ""]
        for m, d in groups:
            out += _def_card(ctx, m, d, 4)
    if fragments:
        out += ["### Action fragments", "",
                "Action-level operators that are not a branch of the next-state relation on their own; "
                "they are used inside the actions above.", ""]
        for m, d in fragments:
            out += _def_card(ctx, m, d, 4)
    return out


def _sec_invariants(ctx: _Ctx) -> list[str]:
    inv = [(m, d) for m, d in ctx.defs if category(d) == CAT_INVARIANT]
    props = [(m, d) for m, d in ctx.defs if category(d) == CAT_PROPERTY]
    cons = [(m, d) for m, d in ctx.defs if category(d) == CAT_CONSTRAINT]
    if not (inv or props or cons):
        return []
    out = ["## <a id=\"sec-invariants\"></a>Invariants and properties", ""]
    model = ctx.spec.model
    if inv:
        tinv = [x for x in inv if ROLE_TYPE_INVARIANT in x[1].roles]
        other = [x for x in inv if ROLE_TYPE_INVARIANT not in x[1].roles]
        out += ["### Invariants", "", "State predicates that must hold in **every** reachable state."
                + (" Checked by TLC when listed under `INVARIANT` in the model." if model else ""), ""]
        for m, d in tinv + other:
            out += _def_card(ctx, m, d, 4)
    if props:
        out += ["### Temporal properties", "", "Properties of whole behaviors (`[]`, `<>`, `~>`, ...).", ""]
        for m, d in props:
            out += _def_card(ctx, m, d, 4)
    if cons:
        out += ["### Constraints", "", "State / action constraints restrict which states TLC explores.", ""]
        for m, d in cons:
            out += _def_card(ctx, m, d, 4)
    return out


def _sec_helpers(ctx: _Ctx) -> list[str]:
    helpers = [(m, d) for m, d in ctx.defs if category(d) == CAT_HELPER]
    if not helpers:
        return []
    out = ["## <a id=\"sec-definitions\"></a>Other definitions", ""]
    out += ["Helper operators, grouped by level (constant-level operators do not depend on variables).", ""]
    for lvl in (Level.CONSTANT, Level.STATE, Level.ACTION, Level.TEMPORAL):
        group = [(m, d) for m, d in helpers if d.level == lvl]
        if not group:
            continue
        title = {Level.CONSTANT: "Constant-level operators", Level.STATE: "State-level operators",
                 Level.ACTION: "Action-level operators", Level.TEMPORAL: "Temporal formulas"}[lvl]
        out += [f"### {title}", ""]
        for m, d in group:
            out += _def_card(ctx, m, d, 4)
    return out


def _sec_assumptions(ctx: _Ctx) -> list[str]:
    items = []
    for m in _module_order(ctx.spec):
        mod = ctx.spec.modules[m]
        for a in mod.assumptions:
            items.append(("ASSUME", a.name, a.source, m, a.loc.line, getattr(a, "doc", None)))
        for t in mod.theorems:
            items.append((t.kind, t.name, t.source, m, t.loc.line, getattr(t, "doc", None)))
    if not items:
        return []
    out = ["## <a id=\"sec-assumptions\"></a>Assumptions and theorems", ""]
    out += ["`ASSUME`s are checked by TLC against the model's constants; theorems are not checked by TLC.", ""]
    for kind, name, source, m, line, doc in items:
        out += [f"**{kind}**" + (f" {code(name)}" if name else "") + f" · 📍 {code(_loc_text(m, line))}", ""]
        if doc:
            out += blockquote(doc_markdown_lines(doc)) + [""]
        out += [fence(ctx.src(source)), ""]
    return out


def _sec_call_graph(ctx: _Ctx) -> list[str]:
    src = mermaid.call_graph(ctx.spec)
    if not src:
        return []
    out = ["## <a id=\"sec-call-graph\"></a>Definition call graph", ""]
    legend = " · ".join(name for _cls, name in mermaid.CALL_GRAPH_LEGEND)
    out += ["An arrow `A → B` means the definition of `A` refers to `B`. Colors by role: " + legend
            + " (see the definition cards for each role).", ""]
    n_nodes = sum(1 for line in src.splitlines() if re.match(r"\s+def_\w+\[", line))
    if n_nodes > 40:
        out += [f"<details><summary>Show the call graph ({n_nodes} definitions)</summary>", ""]
        out += mermaid_block(src) + ["", "</details>", ""]
    else:
        out += mermaid_block(src) + [""]
    return out


def _sec_pluscal(ctx: _Ctx) -> list[str]:
    root = ctx.spec.root_module
    if not root or not root.pluscal:
        return []
    pc = root.pluscal
    out = ["## <a id=\"sec-pluscal\"></a>PlusCal algorithm", ""]
    rows = [["Algorithm", code(pc.algorithm) + (" (fair)" if pc.fair else "")]]
    if pc.processes:
        rows.append(["Processes", _join([code(p) for p in pc.processes])])
    if pc.fair_processes:
        rows.append(["Fair processes", _join([code(p) for p in pc.fair_processes])])
    if pc.labels:
        rows.append(["Labels", _join([code(lbl) for lbl in pc.labels])])
    if pc.loc_line:
        rows.append(["Location", code(_loc_text(root.name, pc.loc_line))])
    rows.append(["Translation", "✅ present (`BEGIN TRANSLATION` block)" if pc.translated
                 else f"{ICON_WARN} missing — run the PlusCal translator"])
    out += table(["", ""], rows) + [""]
    if pc.translated:
        out += ["The actions documented below come from the TLA+ translation, which is what TLC checks.", ""]
    return out


# ---------------------------------------------------------------------------
# TLC results
# ---------------------------------------------------------------------------

_STATUS = {
    "ok": ("TIP", "✅ **No errors found.**"),
    "invariant_violated": ("CAUTION", "❌ **Invariant violated.**"),
    "property_violated": ("CAUTION", "❌ **Temporal property violated.**"),
    "deadlock": ("CAUTION", "⛔ **Deadlock reached.**"),
    "assumption_failed": ("CAUTION", "❌ **An `ASSUME` is false for this model.**"),
    "error": ("WARNING", "⚠️ **TLC reported an error.**"),
    "parse_error": ("WARNING", "⚠️ **The spec or model could not be parsed.**"),
    "cancelled": ("NOTE", "⏹ **Model checking was cancelled.**"),
    "timeout": ("WARNING", "⏱ **Model checking timed out before finishing.**"),
}


def _fmt_int(n: int | None) -> str:
    return "—" if n is None else f"{n:,}"


def _fmt_duration(ms: int | None) -> str:
    if ms is None:
        return "—"
    if ms < 1000:
        return f"{ms} ms"
    s = ms / 1000
    if s < 60:
        return f"{s:.1f} s"
    return f"{int(s // 60)} min {int(s % 60)} s"


def render_trace_markdown(result: TLCResult, *, heading_level: int = 2) -> str:
    """A standalone Markdown section describing a TLC run (status, stats, trace)."""
    h = "#" * heading_level
    kind, msg = _STATUS.get(result.status, ("NOTE", f"**Status: {result.status}**"))
    if result.violated and result.status in ("invariant_violated", "property_violated"):
        msg = msg.replace("violated.**", f"{code(result.violated)} violated.**")
    lines = [f'{h} <a id="sec-tlc"></a>Model checking (TLC)', ""]
    body = [msg]
    if result.summary:
        body.append(" ".join(result.summary.split()))
    lines += alert(kind, body) + [""]
    st = result.stats
    if any(v is not None for v in (st.generated, st.distinct, st.left_on_queue, st.depth, st.duration_ms)):
        lines += table(["States generated", "Distinct states", "Left on queue", "Search depth", "Duration"],
                       [[_fmt_int(st.generated), _fmt_int(st.distinct), _fmt_int(st.left_on_queue),
                         _fmt_int(st.depth), _fmt_duration(st.duration_ms)]],
                       ["---:"] * 5) + [""]
    summary = " ".join(result.summary.split())
    for err in result.errors:
        if " ".join(err.split()) and " ".join(err.split()) in summary:
            continue  # already in the banner
        lines += [fence(err, "text"), ""]
    if result.trace:
        lines += _trace_section(result, heading_level + 1)
    if result.coverage:
        lines += [f"{h}# Coverage", ""]
        rows = [[code(c.action), code(c.loc), _fmt_int(c.distinct), _fmt_int(c.found)] for c in result.coverage]
        lines += table(["Action", "Location", "Distinct states", "Found"], rows, [":---", ":---", "---:", "---:"]) + [""]
        never = [c.action for c in result.coverage if c.found == 0]
        if never:
            lines += alert("WARNING", ["Never enabled during the search: " + _join([code(a) for a in never])]) + [""]
    return "\n".join(lines).rstrip("\n") + "\n"


def _trace_section(result: TLCResult, level: int) -> list[str]:
    h = "#" * level
    real = [s for s in result.trace if s.kind == "state"]
    lines = [f"{h} Counterexample ({len(real)} state{'s' if len(real) != 1 else ''})", ""]
    lasso = [s for s in result.trace if s.kind == "back_to_state"]
    stutter = [s for s in result.trace if s.kind == "stuttering"]
    if lasso and lasso[0].back_to is not None:
        lines += [f"🔁 **Lasso:** after the last state the behavior loops back to **state {lasso[0].back_to}** "
                  "and repeats forever.", ""]
    if stutter:
        lines += ["⏸ **Stuttering:** after the last state the system takes no further (non-stuttering) steps forever.", ""]
    diagram = mermaid.trace_sequence(result)
    if diagram:
        lines += ["Each box shows the variables that changed (in bold); the arrow is the action taken.", ""]
        lines += mermaid_block(diagram) + [""]
    lines += [f"*How values are shown:* {VALUE_LEGEND}.", ""]
    lines += _trace_tables(real)
    raws = [st.raw.strip() for st in result.trace if st.raw.strip()]
    if raws:
        lines += ["<details><summary>Show TLA+ (the states exactly as TLC printed them)</summary>", ""]
        lines += [fence("\n\n".join(raws), "tla"), "", "</details>", ""]
    locs = [(s.index, s.action_loc) for s in real if s.action_loc]
    if locs:
        lines += ["<details><summary>Action locations</summary>", ""]
        lines += [f"- state {i}: {code(loc)}" for i, loc in locs] + ["", "</details>", ""]
    return lines


def _changed(prev: dict | None, values: dict) -> list[str]:
    """Variables whose value differs from the previous state (computed from the full states)."""
    if prev is None:
        return []
    return sorted(v for v in set(values) | set(prev) if values.get(v) != prev.get(v))


def _type_cell(value) -> str:
    return code(friendly_type(value)) + " *(inferred)*"


def _trace_tables(real: list) -> list[str]:
    """The trace as tables: the full first state (Variable | Type | Value), then for every
    step the variables it changed (Variable | Type | Before | After)."""
    out: list[str] = []
    prev = None
    for st in real:
        act = code(st.action) if st.action else "*initial state*"
        out += [f"**State {st.index}** — {act}", ""]
        if prev is None:
            rows = [[code(k), _type_cell(v), code(friendly_value(v))] for k, v in sorted(st.values.items())]
            out += table(["Variable", "Type", "Value"], rows) + [""]
        else:
            changed = _changed(prev, st.values)
            if not changed:
                out += ["*No variable changes.*", ""]
            else:
                rows = []
                for k in changed:
                    b = code(friendly_value(prev[k])) if k in prev else "—"
                    a = code(friendly_value(st.values[k])) if k in st.values else "—"
                    rows.append([code(k), _type_cell(st.values.get(k, prev.get(k))), b, a])
                out += table(["Variable", "Type", "Before", "After"], rows) + [""]
        prev = st.values
    return out


def render_graph_markdown(graph: StateGraph, *, max_nodes: int = 60, heading_level: int = 2) -> str:
    """Markdown section for a reachable state graph."""
    h = "#" * heading_level
    inits = sum(1 for n in graph.nodes if n.initial)
    lines = [f'{h} <a id="sec-state-graph"></a>Reachable state graph', ""]
    lines += [f"{len(graph.nodes):,} state(s) ({inits} initial, highlighted in green), {len(graph.edges):,} transition(s)"
              + ("." if graph.complete else " — **exploration was truncated**, more states exist."), ""]
    src = mermaid.state_graph(graph, max_nodes=max_nodes)
    if src:
        lines += mermaid_block(src) + [""]
    elif graph.nodes:
        lines += alert("NOTE", [f"The graph has more than {max_nodes} states, which is too large to draw readably. "
                                "Use `tlaviz graph --format json` or the interactive explorer (`tlaviz serve`)."]) + [""]
    return "\n".join(lines).rstrip("\n") + "\n"


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

# (anchor, title, builder, site page)
_SECTIONS: list[tuple[str, str, Section, str]] = [
    ("sec-glance", "At a glance", _sec_glance, "index.md"),
    ("sec-diagnostics", "Diagnostics", _sec_diagnostics, "index.md"),
    ("sec-model", "Model", _sec_model, "index.md"),
    ("sec-modules", "Modules", _sec_modules, "index.md"),
    ("sec-pluscal", "PlusCal", _sec_pluscal, "index.md"),
    ("sec-variables", "Variables", _sec_variables, "index.md"),
    ("sec-constants", "Constants", _sec_constants, "index.md"),
    ("sec-behavior", "Init / Next / Spec", _sec_behavior, "index.md"),
    ("sec-next", "Next-state relation", _sec_next_tree, "index.md"),
    ("sec-matrix", "Actions × variables", _sec_matrix, "index.md"),
    ("sec-state-machines", "State machines", _sec_state_machines, "index.md"),
    ("sec-actions", "Actions", _sec_actions, "actions.md"),
    ("sec-invariants", "Invariants & properties", _sec_invariants, "definitions.md"),
    ("sec-definitions", "Other definitions", _sec_helpers, "definitions.md"),
    ("sec-assumptions", "Assumptions", _sec_assumptions, "definitions.md"),
    ("sec-call-graph", "Call graph", _sec_call_graph, "definitions.md"),
]

_CAT_PAGE = {
    CAT_ACTION: "actions.md",
    CAT_BEHAVIOR: "index.md",
    CAT_INVARIANT: "definitions.md",
    CAT_PROPERTY: "definitions.md",
    CAT_CONSTRAINT: "definitions.md",
    CAT_HELPER: "definitions.md",
}


def _finish(lines: list[str]) -> str:
    text = "\n".join(lines)
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip("\n") + "\n"


def render_markdown(spec: SpecIR, *, tlc: TLCResult | None = None, graph: StateGraph | None = None,
                    unicode: bool = False, max_graph_nodes: int = 60) -> str:
    """Render the whole spec as one cross-linked Markdown document."""
    ctx = _build_ctx(spec, unicode)
    built = [(anchor, title, fn(ctx)) for anchor, title, fn, _page in _SECTIONS]
    toc = [(title, anchor) for anchor, title, body in built if body and anchor != "sec-glance"]
    extra: list[str] = []
    if tlc is not None:
        toc.append(("Model checking", "sec-tlc"))
        extra += [render_trace_markdown(tlc), ""]
    if graph is not None:
        toc.append(("State graph", "sec-state-graph"))
        extra += [render_graph_markdown(graph, max_nodes=max_graph_nodes), ""]
    lines = _sec_header(ctx) + _sec_toc(ctx, toc)
    for _a, _t, body in built:
        lines += body
    lines += extra
    return _finish(lines)


def render_site(spec: SpecIR, out_dir: str, **kwargs) -> list[str]:
    """Write a multi-page site (``index.md``, ``actions.md``, ``definitions.md``) into ``out_dir``.

    Accepts the same keyword arguments as :func:`render_markdown`.  Returns the
    written paths relative to ``out_dir`` (sorted).
    """
    tlc = kwargs.get("tlc")
    graph = kwargs.get("graph")
    unicode = kwargs.get("unicode", False)
    max_graph_nodes = kwargs.get("max_graph_nodes", 60)
    ctx = _build_ctx(spec, unicode)
    for anchor, _t, _fn, page in _SECTIONS:
        ctx.anchor_page[anchor] = page
    for mod, d in ctx.defs:
        ctx.anchor_page[ctx.def_anchor[(mod, d.name)]] = _CAT_PAGE[category(d)]
    for sm in spec.state_machines:
        ctx.anchor_page[f"sm-{sm.variable}"] = "index.md"
    for v in ctx.variables:
        ctx.anchor_page[f"var-{v}"] = "index.md"
    for c in ctx.constants:
        ctx.anchor_page[f"const-{c}"] = "index.md"
    ctx.anchor_page["sec-tlc"] = "index.md"
    ctx.anchor_page["sec-state-graph"] = "index.md"

    pages: dict[str, list[str]] = {"index.md": [], "actions.md": [], "definitions.md": []}
    titles = {"index.md": "Overview", "actions.md": "Actions", "definitions.md": "Definitions"}
    toc: list[tuple[str, str]] = []
    for anchor, title, fn, page in _SECTIONS:
        ctx.page = page
        body = fn(ctx)
        if body:
            pages[page] += body
            if anchor != "sec-glance":
                toc.append((title, anchor))
    if tlc is not None:
        toc.append(("Model checking", "sec-tlc"))
    if graph is not None:
        toc.append(("State graph", "sec-state-graph"))

    written = []
    os.makedirs(out_dir, exist_ok=True)
    for page in ("index.md", "actions.md", "definitions.md"):
        ctx.page = page
        nav = " · ".join(f"**{titles[p]}**" if p == page else f"[{titles[p]}]({p})" for p in pages)
        if page == "index.md":
            head = _sec_header(ctx) + [nav, ""] + _sec_toc(ctx, toc)
        else:
            head = [f"# {titles[page]} of module {code(spec.root)}", "", nav, ""]
        body = pages[page]
        if not body:
            body = ["*Nothing to show.*", ""]
        lines = head + body
        if page == "index.md":
            if tlc is not None:
                lines += [render_trace_markdown(tlc), ""]
            if graph is not None:
                lines += [render_graph_markdown(graph, max_nodes=max_graph_nodes), ""]
        with open(os.path.join(out_dir, page), "w", encoding="utf-8", newline="\n") as f:
            f.write(_finish(lines))
        written.append(page)
    return sorted(written)


__all__ = [
    "render_markdown",
    "render_trace_markdown",
    "render_graph_markdown",
    "render_site",
    "code",
    "cell",
    "fence",
]
