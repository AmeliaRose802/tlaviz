// Plain-English "Prose" trees (tlaviz/review_types.py) → DOM, with clickable
// {{def:X}} / {{var:x}} / {{const:C}} / {{action:A}} chips, drill-down popovers
// and "verbatim TLA+" hover tooltips.
/* global CodeMirror */
import { h, clear } from "./util.js";

const MARKUP = /\{\{path:([a-z]+):([^|}]+)\|((?:(?!\}\}).)+)\}\}|\{\{(def|var|const|action):([^}]+)\}\}|`([^`]+)`/g;

// Until the analyzer emits {{path:…}} everywhere: a chip directly followed by `[…]` / `.field`
// text is one lookup, e.g. {{var:nextSeq}}[`client`] → {{path:var:nextSeq|nextSeq[client]}}.
const GLUE = /\{\{(var|const|def):([^}|]+)\}\}((?:\[(?:[^\[\]{}]|\{\{\w+:[^}]+\}\}|\[(?:[^\[\]{}]|\{\{\w+:[^}]+\}\})*\])+\]|\.[A-Za-z_]\w*)+)/g;
function glue(text) {
  return String(text || "").replace(GLUE, (m, kind, name, rest) => {
    const plain = rest
      .replace(/\{\{path:[a-z]+:[^|}]+\|([^}]+)\}\}/g, "$1") // nested lookup → its text
      .replace(/\{\{\w+:([^}]+)\}\}/g, "$1")
      .replace(/`/g, "").replace(/\s*,\s*/g, ", ");
    return `{{path:${kind}:${name}|${name}${plain}}}`;
  });
}

/** Plain description of a lookup path, e.g. "entry i of executionLog, then its client field". */
export function describePath(base, rest) {
  const segs = [];
  const r = String(rest);
  for (let i = 0; i < r.length;) {
    if (r[i] === "[") {
      let d = 0;
      let j = i;
      for (; j < r.length; j++) { if (r[j] === "[") d++; else if (r[j] === "]" && --d === 0) break; }
      segs.push({ idx: r.slice(i + 1, j).trim() });
      i = j + 1;
    } else if (r[i] === ".") {
      const m = /^\.([A-Za-z_]\w*)/.exec(r.slice(i));
      if (!m) break;
      segs.push({ field: m[1] });
      i += m[0].length;
    } else i++;
  }
  if (!segs.length) return base;
  if (segs.length === 1) return segs[0].idx != null ? `lookup: the value of ${base} for key ${segs[0].idx}` : `the ${segs[0].field} field of ${base}`;
  return segs.map((sg, i) => (i === 0
    ? (sg.idx != null ? `entry ${sg.idx} of ${base}` : `the ${sg.field} field of ${base}`)
    : (sg.idx != null ? `then its entry ${sg.idx}` : `then its ${sg.field} field`))).join(", ");
}

/** Plain-language meaning of TLA+ notation, shown when hovering code tokens. */
export const NOTATION = {
  "\\E": "there is some … (\\E x \\in S : P = there is some x in S for which P holds)",
  "\\A": "for every … (\\A x \\in S : P = P holds for every x in S)",
  "/\\": "and",
  "\\/": "or",
  "~": "not",
  "=>": "if … then …",
  "<=>": "… exactly when …",
  "\\in": "is one of / is in",
  "\\notin": "is not in",
  "\\subseteq": "every element is also in (subset)",
  "\\cup": "everything in either (union)",
  "\\union": "everything in either (union)",
  "\\cap": "only what is in both (intersection)",
  "\\intersect": "only what is in both (intersection)",
  "\\": "set difference: everything in the first but not the second",
  "'": "the value after the step (x' = the new value of x)",
  "UNCHANGED": "stays the same during this step",
  "<<": "start of a list / tuple (<<>> = empty list)",
  ">>": "end of a list / tuple",
  "|->": "maps to (field: value, or key → value)",
  ":>": "maps to (a one-entry map)",
  "@@": "merge two maps",
  "[]": "always (in every state from now on)",
  "<>": "eventually (at some point in the future)",
  "~>": "leads to: whenever the left holds, the right eventually holds",
  "EXCEPT": "a copy with some entries changed",
  "CHOOSE": "pick a value with the given property (always the same one)",
  "DOMAIN": "the keys of a map / the positions of a list",
  "SUBSET": "all subsets of",
  "UNION": "everything in any of the sets",
  "ENABLED": "this step could happen now",
  "==": "is defined as",
  "#": "does not equal",
  "/=": "does not equal",
  "..": "the numbers from … to …",
  "\\o": "join two lists",
  "\\X": "all pairs (cartesian product)",
  "LET": "with these local definitions …",
  "IN": "… in this expression",
  "IF": "if", "THEN": "then", "ELSE": "otherwise",
  "WF_": "weak fairness: if the step stays possible, it eventually happens",
  "SF_": "strong fairness: if the step is possible again and again, it eventually happens",
  "TRUE": "true", "FALSE": "false",
};

/** Syntax-highlight TLA+ text into a <pre> using the CodeMirror mode (read-only, no editor). */
export function highlightTla(text, { mode = "tlaplus", inline = false } = {}) {
  const pre = h(inline ? "code.tla-inline.cm-s-tlaviz" : "pre.tla-code.cm-s-tlaviz");
  if (!window.CodeMirror || !CodeMirror.getMode) {
    pre.textContent = text;
    return pre;
  }
  const m = CodeMirror.getMode({ indentUnit: 2 }, mode);
  const state = CodeMirror.startState(m);
  const lines = String(text).split("\n");
  lines.forEach((line, i) => {
    const stream = new CodeMirror.StringStream(line, 4);
    if (!line.length && m.blankLine) m.blankLine(state);
    while (!stream.eol()) {
      const style = m.token(stream, state);
      const tok = stream.current();
      const meaning = NOTATION[tok];
      pre.append(style || meaning
        ? h("span", { class: [style ? style.split(" ").map((s) => "cm-" + s).join(" ") : "", meaning ? "has-meaning" : ""].join(" "), title: meaning || undefined }, tok)
        : document.createTextNode(tok));
      stream.start = stream.pos;
    }
    if (i < lines.length - 1) pre.append("\n");
  });
  return pre;
}

// ---------------------------------------------------------------------------
// Tooltip showing the verbatim TLA+ behind an English sentence.

let tip = null;
function ensureTip() {
  if (!tip) {
    tip = h("div.tla-tip", { role: "tooltip", hidden: true });
    document.body.append(tip);
  }
  return tip;
}

export function attachTlaTip(el, tla) {
  if (!tla) return;
  el.dataset.tla = "1";
  const show = () => {
    const t = ensureTip();
    clear(t).append(h("div.tla-tip-head", "TLA+ source of this sentence"), highlightTla(tla));
    t.hidden = false;
    const r = el.getBoundingClientRect();
    const w = Math.min(560, window.innerWidth - 24);
    t.style.maxWidth = w + "px";
    const left = Math.max(12, Math.min(r.left, window.innerWidth - w - 12));
    t.style.left = left + "px";
    const below = r.bottom + 8;
    t.style.top = below + "px";
    requestAnimationFrame(() => {
      const th = t.getBoundingClientRect().height;
      if (below + th > window.innerHeight - 8) t.style.top = Math.max(8, r.top - th - 8) + "px";
    });
  };
  const hide = () => { if (tip) tip.hidden = true; };
  el.addEventListener("mouseenter", show);
  el.addEventListener("mouseleave", hide);
  el.addEventListener("focus", show);
  el.addEventListener("blur", hide);
}

// ---------------------------------------------------------------------------
// Popover with drill-down history.

let pop = null;
let popStack = [];
let popAnchor = null;

function closePopover() {
  if (pop) pop.remove();
  pop = null;
  popStack = [];
  document.removeEventListener("mousedown", outside, true);
  document.removeEventListener("keydown", onPopKey, true);
  if (popAnchor && popAnchor.focus) popAnchor.focus();
  popAnchor = null;
}
function outside(ev) {
  if (pop && !pop.contains(ev.target) && !ev.target.closest(".chip-ref")) closePopover();
}
function onPopKey(ev) {
  if (ev.key === "Escape") { ev.stopPropagation(); ev.preventDefault(); closePopover(); }
}

function renderPopover() {
  const entry = popStack[popStack.length - 1];
  clear(pop);
  const head = h("div.pop-head");
  if (popStack.length > 1) head.append(h("button.btn.sm.ghost", { title: "Back", onclick: () => { popStack.pop(); renderPopover(); } }, "←"));
  head.append(h("div.pop-title", entry.title), h("span.grow"), h("button.btn.sm.ghost", { title: "Close (Esc)", "aria-label": "Close", onclick: closePopover }, "✕"));
  pop.append(head, h("div.pop-body", entry.body()));
}

export function openPopover(anchor, title, body) {
  if (tip) tip.hidden = true;
  const fresh = !pop;
  if (fresh) {
    pop = h("div.popover", { role: "dialog", "aria-label": title });
    document.body.append(pop);
    document.addEventListener("mousedown", outside, true);
    document.addEventListener("keydown", onPopKey, true);
    popAnchor = anchor;
    const r = anchor.getBoundingClientRect();
    const w = Math.min(520, window.innerWidth - 24);
    pop.style.width = w + "px";
    pop.style.left = Math.max(12, Math.min(r.left, window.innerWidth - w - 12)) + "px";
    pop.style.top = Math.min(r.bottom + 6, window.innerHeight - 200) + "px";
  }
  popStack.push({ title, body });
  renderPopover();
  const btn = pop.querySelector(".pop-head .btn:last-child");
  if (btn) btn.focus();
}

// ---------------------------------------------------------------------------
// Inline markup.

/**
 * ctx: {
 *   onRef(kind, name, chipEl)   // click on a chip
 *   label(kind, name) -> string // optional display text
 * }
 */
export function renderInlineMarkup(text, ctx = {}) {
  const frag = document.createDocumentFragment();
  text = glue(text);
  const str = String(text || "");
  const re = new RegExp(MARKUP.source, "g");
  let last = 0;
  let m;
  while ((m = re.exec(str))) {
    const [all, pkind, pname, ptext, kind, name, code] = m;
    if (m.index > last) frag.append(str.slice(last, m.index));
    last = m.index + all.length;
    if (pkind) frag.append(pathChip(pkind, pname.trim(), ptext, ctx));
    else if (kind) {
      const call = (kind === "def" || kind === "action") ? shortCallArgs(str, last) : null;
      if (call) {
        frag.append(callChip(kind, name.trim(), call.args, ctx));
        last = call.end;
        re.lastIndex = last;
      } else frag.append(refChip(kind, name.trim(), ctx));
    } else frag.append(h("code.lit", code));
  }
  if (last < str.length) frag.append(str.slice(last));
  return frag;
}

/** "(args)" right after position i, when short and simple (no nested sentences). */
function shortCallArgs(str, i) {
  if (str[i] !== "(") return null;
  let depth = 0;
  let j = i;
  for (; j < str.length; j++) {
    if (str[j] === "(") depth++;
    else if (str[j] === ")" && --depth === 0) break;
  }
  if (depth !== 0 || j >= str.length) return null;
  const args = str.slice(i + 1, j);
  const plain = plainText(args).replace(/`/g, "").trim();
  if (!plain || plain.length > 40 || /[()]/.test(plain)) return null;
  if (!/^[^\s,]+(\s*,\s*[^\s,]+)*$/.test(plain)) return null;
  return { args, end: j + 1 };
}

/** One pill for Name(args): name in the definition/step color, args muted inside; nested chips stay clickable. */
function callChip(kind, name, args, ctx) {
  const plain = plainText(args).replace(/`/g, "").trim();
  const inner = h("span.path-rest", "(");
  const argFrag = renderInlineMarkup(args.replace(/`([^`]+)`/g, "$1"), ctx);
  inner.append(argFrag, ")");
  const what = kind === "action" ? "the step" : "the definition";
  const chip = h("span.chip-ref.chip-path.chip-call", { class: `ref-${kind}`, role: "button", tabIndex: 0, "data-kind": kind, "data-name": name,
    title: `uses ${what} ${name} with ${plain} — click to explain ${name}` }, h("span.path-base", name), inner);
  const open = (ev) => {
    ev.preventDefault();
    ev.stopPropagation();
    if (ctx.onRef) ctx.onRef(kind, name, chip);
  };
  chip.addEventListener("click", open);
  chip.addEventListener("keydown", (ev) => { if (ev.key === "Enter" || ev.key === " ") open(ev); });
  for (const fn of chipEnhancers[kind] || []) fn(chip, name);
  return chip;
}

const KIND_TITLE = { def: "definition", var: "state variable", const: "model constant", action: "step" };

const chipEnhancers = {};
/** Let other modules add behaviour to chips of one kind (e.g. step-popover.js: hover on steps). */
export function registerChipEnhancer(kind, fn) {
  (chipEnhancers[kind] ||= []).push(fn);
}

export function refChip(kind, name, ctx = {}) {
  const label = ctx.label ? ctx.label(kind, name) : name;
  const chip = h(
    "button.chip-ref",
    { class: `ref-${kind}`, type: "button", title: `${KIND_TITLE[kind]} ${name} — click to explain`, "data-kind": kind, "data-name": name },
    label,
  );
  chip.addEventListener("click", (ev) => {
    ev.preventDefault();
    ev.stopPropagation();
    if (ctx.onRef) ctx.onRef(kind, name, chip);
  });
  for (const fn of chipEnhancers[kind] || []) fn(chip, name);
  return chip;
}

/** One pill for a lookup like nextSeq[client] or executionLog[i].client; clicks explain the base name. */
export function pathChip(kind, base, pathText, ctx = {}) {
  const t = String(pathText);
  const rest = t.startsWith(base) ? t.slice(base.length) : t.replace(/^[^[.]*/, "");
  if (!KIND_TITLE[kind]) {
    // e.g. a bound name (reply.seq): one pill, nothing to explain
    return h("code.lit.chip-path.ref-bound", { title: describePath(base, rest) }, h("span.path-base", base), h("span.path-rest", rest));
  }
  const chip = h("button.chip-ref.chip-path", { class: `ref-${kind}`, type: "button", "data-kind": kind, "data-name": base,
    title: `${describePath(base, rest)} — click to explain ${base}` },
  h("span.path-base", base), h("span.path-rest", rest));
  chip.addEventListener("click", (ev) => {
    ev.preventDefault();
    ev.stopPropagation();
    if (ctx.onRef) ctx.onRef(kind, base, chip);
  });
  for (const fn of chipEnhancers[kind] || []) fn(chip, base);
  return chip;
}

/** Strip markup for plain text (titles, tooltips). */
export function plainText(text) {
  return String(text || "").replace(MARKUP, (m, pkind, pname, ptext, kind, name, code) => (pkind ? ptext : kind ? name : code));
}

// ---------------------------------------------------------------------------
// Prose trees. Nodes with a logical role (Prose.role) get an unambiguous layout:
// IF / THEN / OTHERWISE rows, AND / OR joined rows, "For every …" headers with an
// indented body, and an "It is NOT the case that" box. Nodes without a role keep
// the nested-bullet rendering.

const GENERIC = {
  all: /^All of the following hold:?$/,
  any: /^At least one of the following holds:?$/,
};

/** The node's role: Prose.role when set, else inferred from the analyzer's fixed phrases. */
export function proseRole(p) {
  if (!p) return null;
  if (p.role) return p.role;
  const t = String(p.text || "").trim();
  const n = (p.children || []).length;
  if (!n) return null;
  if (GENERIC.all.test(t)) return "all";
  if (GENERIC.any.test(t)) return "any";
  if (t === "If the following holds:" && n === 2) return "if";
  if (/^If .+, then:$/.test(t) && n === 1) return "if";
  if (/^Depending on whether .+:$/.test(t)) return "if";
  if (/^(then|If so):$/i.test(t)) return "then";
  if (/^Otherwise:$/i.test(t)) return "else";
  if (t === "The first matching case applies:") return "case";
  if (/^It is not true that:?$/.test(t)) return "not";
  if (/^For every .+:$/.test(t)) return "forall";
  if (/^There is some .+:$/.test(t)) return "exists";
  return null;
}

function textLine(prose, ctx, text = prose.text) {
  const line = h("span.prose-text", { tabIndex: prose.tla ? 0 : undefined, class: prose.fallback ? "fallback" : "" });
  if (prose.fallback) {
    line.append(h("span.fallback-tag", { title: "No plain-English rule applies to this part, so the exact TLA+ is shown." }, "TLA+"), " ");
    const code = String(text || "").replace(/^`|`$/g, "");
    line.append(highlightTla(prose.tla || code, { inline: true }));
  } else {
    line.append(renderInlineMarkup(text, ctx));
    attachTlaTip(line, prose.tla);
  }
  return line;
}

/** Body of a then/else/if-so node: its single child, or its children joined with AND. */
function branchBody(node, ctx) {
  const kids = node.children || [];
  if (!kids.length) return textLine(node, ctx, String(node.text || "").replace(/^(then|if so|otherwise)\s*:?\s*/i, ""));
  if (kids.length === 1) return renderNode(kids[0], ctx);
  return joined(kids, "AND", ctx);
}

function joined(kids, word, ctx, tla) {
  const box = h("div.pr-join", { class: word === "OR" ? "pr-or" : "pr-and" });
  kids.forEach((k, i) => box.append(h("div.pr-join-row", h("span.pr-conn", { "aria-hidden": i ? undefined : "true" }, i ? word : ""), h("div.pr-cell", renderNode(k, ctx)))));
  if (tla) attachTlaTip(box, tla);
  return box;
}

function row(label, body, cls = "") {
  return h("div.pr-row", { class: cls }, h("span.pr-label", label), h("div.pr-cell", body));
}

function ifBlock(p, ctx) {
  const kids = p.children || [];
  const isBranch = (k) => ["then", "else"].includes(proseRole(k));
  const conds = kids.filter((k) => !isBranch(k));
  const thens = kids.filter((k) => proseRole(k) === "then");
  const elses = kids.filter((k) => proseRole(k) === "else");
  const box = h("div.pr-if");
  const t = String(p.text || "").trim();
  let condText = null;
  const m = /^If (.+), then:$/.exec(t) || /^Depending on whether (.+):$/.exec(t);
  if (m && !/^the following holds$/.test(m[1])) condText = m[1];
  if (condText) box.append(row("IF", textLine(p, ctx, condText)));
  else if (conds.length) box.append(row("IF", conds.length === 1 ? renderNode(conds[0], ctx) : joined(conds, "AND", ctx)));
  else box.append(row("IF", textLine(p, ctx)));
  // "If X, then:" carries the consequence as its only (role-less) child.
  if (!thens.length && condText && conds.length) box.append(row("THEN", conds.length === 1 ? renderNode(conds[0], ctx) : joined(conds, "AND", ctx), "pr-then"));
  for (const k of thens) box.append(row("THEN", branchBody(k, ctx), "pr-then"));
  for (const k of elses) box.append(row("OTHERWISE", branchBody(k, ctx), "pr-else"));
  if (p.tla) attachTlaTip(box.firstChild.firstChild, p.tla);
  return box;
}

function caseBlock(p, ctx) {
  const box = h("div.pr-case", h("div.pr-head", textLine(p, ctx)));
  for (const k of p.children || []) {
    const r = proseRole(k);
    const m = /^If (.+):$/.exec(String(k.text || "").trim());
    if (r === "else") box.append(row("OTHERWISE", branchBody(k, ctx), "pr-else"));
    else if (m) box.append(h("div.pr-if", row("IF", textLine(k, ctx, m[1])), row("THEN", branchBody(k, ctx), "pr-then")));
    else box.append(renderNode(k, ctx));
  }
  return box;
}

function renderNode(p, ctx) {
  const role = proseRole(p);
  const kids = p.children || [];
  if (!kids.length) return textLine(p, ctx);
  switch (role) {
    case "if": return ifBlock(p, ctx);
    case "then": case "else": return branchBody(p, ctx);
    case "all": case "any": {
      const t = String(p.text || "").trim();
      const generic = GENERIC[role].test(t);
      const body = joined(kids, role === "all" ? "AND" : "OR", ctx, generic ? p.tla : null);
      return generic ? body : h("div.pr-group", h("div.pr-head", textLine(p, ctx)), body);
    }
    case "forall": case "exists":
      return h("div.pr-quant", { class: `pr-${role}` }, h("div.pr-head", textLine(p, ctx)),
        h("div.pr-indent", kids.length === 1 ? renderNode(kids[0], ctx) : joined(kids, "AND", ctx)));
    case "not":
      return h("div.pr-not", h("div.pr-not-label", "It is NOT the case that"),
        h("div.pr-cell", kids.length === 1 ? renderNode(kids[0], ctx) : kids.length ? joined(kids, "AND", ctx) : textLine(p, ctx, String(p.text || "").replace(/^It is not true that:?\s*/, ""))));
    case "case": return caseBlock(p, ctx);
    default: {
      const line = textLine(p, ctx);
      if (!kids.length) return line;
      // Roles nested under a plain node still get their structured layout.
      return h("div.pr-plain", line, h("ul.prose-list", kids.map((c) => h("li", renderNode(c, ctx)))));
    }
  }
}

/** Render a Prose tree (structured by role; nested bullets for role-less nodes). */
export function renderProse(prose, ctx = {}, { root = true } = {}) {
  if (!prose) return h("span.muted", "—");
  const node = renderNode(prose, ctx);
  return root ? h("div.prose", node) : node;
}
