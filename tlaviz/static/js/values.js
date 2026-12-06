// Rendering of TLC values in tlaviz's tagged JSON form (see tlaviz/results.py):
//   {"t":"int"|"bool"|"str"|"model"|"set"|"seq"|"record"|"fn"|"raw", "v": ...}
// Two notations: "friendly" (default; developer-style, see friendly.js) and "tla" (verbatim
// TLA+ for experts).  The global toggle lives in app.js ("Show TLA+ notation").
import { h } from "./util.js";
import { friendlyValue, friendlyType, variant, MODEL_VALUE_HINT } from "./friendly.js";

let notation = (() => { try { return localStorage.getItem("tlaviz.notation") || "friendly"; } catch { return "friendly"; } })();
let valueCtx = null; // model value -> constant set, e.g. {c1: "Clients"}
let typeProvider = null; // (variable) -> {tag, tla} | null

export const getNotation = () => notation;
export function setNotation(n) {
  notation = n === "tla" ? "tla" : "friendly";
  try { localStorage.setItem("tlaviz.notation", notation); } catch { /* ignore */ }
}
export function setValueContext(ctx) { valueCtx = ctx && Object.keys(ctx).length ? ctx : null; }
export function setTypeProvider(fn) { typeProvider = fn; }

/** Canonical text of a tagged value for equality: record fields are unordered (TLC may print
 *  them in different orders in different states), so they are sorted by field name. */
export function canon(v) {
  if (v === null || typeof v !== "object") return JSON.stringify(v);
  if (!Array.isArray(v) && v.t === "record" && Array.isArray(v.v)) {
    return `{"t":"record","v":[${[...v.v].sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0)).map(([k, x]) => `[${JSON.stringify(k)},${canon(x)}]`).join(",")}]}`;
  }
  if (Array.isArray(v)) return "[" + v.map(canon).join(",") + "]";
  return "{" + Object.keys(v).sort().map((k) => JSON.stringify(k) + ":" + canon(v[k])).join(",") + "}";
}

export const valuesEqual = (a, b) => canon(a) === canon(b);

const TLA_STR_ESC = { "\\": "\\\\", '"': '\\"', "\n": "\\n", "\t": "\\t", "\r": "\\r", "\f": "\\f" };

/** Format a tagged value as (valid) TLA+ text. */
export function formatTla(v) {
  if (!v || typeof v !== "object") return String(v);
  switch (v.t) {
    case "int": return String(v.v);
    case "bool": return v.v ? "TRUE" : "FALSE";
    case "str": return '"' + String(v.v).replace(/[\\"\n\t\r\f]/g, (c) => TLA_STR_ESC[c]) + '"';
    case "model": return String(v.v);
    case "set": return "{" + v.v.map(formatTla).join(", ") + "}";
    case "seq": return "<<" + v.v.map(formatTla).join(", ") + ">>";
    case "record": return "[" + v.v.map(([k, x]) => `${k} |-> ${formatTla(x)}`).join(", ") + "]";
    case "fn":
      if (!v.v.length) return "<<>>";
      return "(" + v.v.map(([k, x]) => `${formatTla(k)} :> ${formatTla(x)}`).join(" @@ ") + ")";
    case "raw": return String(v.v);
    default: return JSON.stringify(v);
  }
}

/** Display text for a value in the current notation (friendly by default). */
export function formatValue(v, maxLen = null) {
  if (notation === "tla") return formatTla(v);
  return friendlyValue(v, { ctx: valueCtx, maxLen });
}

/** Developer-style type of a value ("Map<Clients, number>"). */
export function valueType(v) {
  return friendlyType(v, { ctx: valueCtx });
}

const isComposite = (v) => v && ["set", "seq", "record", "fn"].includes(v.t);

function punct(s) {
  return h("span.v-punct", s);
}

function modelSpan(name) {
  const set = valueCtx && valueCtx[name];
  return h("span.v.v-model", { title: `${MODEL_VALUE_HINT}${set ? ` — one of ${set}` : ""}` }, String(name));
}

function join(open, list, sep, close) {
  const span = h("span.v", open);
  list.forEach((it, i) => {
    if (i) span.append(typeof sep === "string" ? punct(sep) : sep.cloneNode(true));
    span.append(it);
  });
  span.append(close);
  return span;
}

/** Inline, syntax-colored rendering (current notation). */
export function renderInline(v) {
  if (!v || typeof v !== "object") return h("span.v", String(v));
  if (notation === "tla") return renderInlineTla(v);
  switch (v.t) {
    case "int": return h("span.v.v-int", String(v.v));
    case "bool": return h("span.v.v-bool", v.v ? "true" : "false");
    case "str": return h("span.v.v-str", JSON.stringify(String(v.v)));
    case "model": return modelSpan(v.v);
    case "raw": return h("span.v.v-raw", String(v.v));
    case "seq": return v.v.length ? join(punct("["), v.v.map(renderInline), ", ", punct("]")) : h("span.v.vempty", "empty list");
    case "set": return v.v.length ? join(punct("{"), v.v.map(renderInline), ", ", punct("}")) : h("span.v.vempty", "empty set");
    case "record": {
      const vr = variant(v.v);
      if (vr) {
        const [name, rest] = vr;
        if (!rest.length) return h("span.v.v-variant", name);
        return join(h("span", h("span.v-variant", name), punct(" { ")), rest.map(([k, x]) => h("span", h("span.vkey-inline", k), punct(": "), renderInline(x))), ", ", punct(" }"));
      }
      return v.v.length ? join(punct("{ "), v.v.map(([k, x]) => h("span", h("span.vkey-inline", k), punct(": "), renderInline(x))), ", ", punct(" }")) : h("span.v.vempty", "empty record");
    }
    case "fn": {
      if (!v.v.length) return h("span.v.vempty", "empty map");
      const kv = v.v.map(([k, x]) => h("span", renderInline(k), punct(" → "), renderInline(x)));
      return kv.length === 1 ? h("span.v", kv[0]) : join(punct("{ "), kv, ", ", punct(" }"));
    }
    default: return h("span.v.v-raw", JSON.stringify(v));
  }
}

function renderInlineTla(v) {
  switch (v.t) {
    case "int": return h("span.v.v-int", String(v.v));
    case "bool": return h("span.v.v-bool", v.v ? "TRUE" : "FALSE");
    case "str": return h("span.v.v-str", formatTla(v));
    case "model": return modelSpan(v.v);
    case "raw": return h("span.v.v-raw", String(v.v));
    case "set": return join(punct("{"), v.v.map(renderInlineTla), ", ", punct("}"));
    case "seq": return join(punct("<<"), v.v.map(renderInlineTla), ", ", punct(">>"));
    case "record": return join(punct("["), v.v.map(([k, x]) => h("span", h("span.vkey-inline", k), punct(" |-> "), renderInlineTla(x))), ", ", punct("]"));
    case "fn":
      if (!v.v.length) return h("span.v", punct("<<>>"));
      return join(punct("("), v.v.map(([k, x]) => h("span", renderInlineTla(k), punct(" :> "), renderInlineTla(x))), punct(" @@ "), punct(")"));
    default: return h("span.v.v-raw", JSON.stringify(v));
  }
}

function children(v) {
  switch (v.t) {
    case "set": return v.v.map((x) => ({ key: null, ckey: canon(x), value: x }));
    case "seq": return v.v.map((x, i) => ({ key: String(i + 1), ckey: String(i + 1), value: x }));
    case "record": {
      const vr = notation === "tla" ? null : variant(v.v);
      return (vr ? vr[1] : v.v).map(([k, x]) => ({ key: k, ckey: k, value: x }));
    }
    case "fn": return v.v.map(([k, x]) => ({ key: k, ckey: canon(k), value: x }));
    default: return [];
  }
}

function kindText(v, n) {
  if (notation === "tla") return `${{ set: "set", seq: "sequence", record: "record", fn: "function" }[v.t]} · ${n}`;
  if (v.t === "record") {
    const vr = variant(v.v);
    return `${vr ? vr[0] : "record"} · ${n} field${n === 1 ? "" : "s"}`;
  }
  const unit = v.t === "fn" ? (n === 1 ? "entry" : "entries") : n === 1 ? "item" : "items";
  return `${valueType(v)} · ${n} ${unit}`;
}

/**
 * Render a value as a collapsible tree.  When `prev` is given, sub-values that
 * differ from `prev` are highlighted (and their branches opened).
 * Friendly notation: maps as "key → value" rows, lists as "item 1" rows,
 * sets as bullet rows, records as "field: value" rows.
 */
export function renderValue(v, prev, { depth = 0, inlineMax = 56 } = {}) {
  if (!isComposite(v)) return renderInline(v);
  const text = formatValue(v);
  const same = prev === undefined || canon(prev) === canon(v);
  if (!v.v.length) return renderInline(v);
  if (text.length <= 24 || (text.length <= inlineMax && (same || !isComposite(prev) || prev.t !== v.t))) return renderInline(v);
  const kids = children(v);
  const prevKids = new Map();
  if (prev && isComposite(prev) && prev.t === v.t) for (const c of children(prev)) prevKids.set(c.ckey, c.value);
  const changedKids = !same && prev !== undefined;
  const details = h("details.vtree");
  if (depth < 1 || (changedKids && depth < 4)) details.open = true;
  const preview = text.length > 90 ? text.slice(0, 87) + "…" : text;
  details.append(h("summary", h("span.vkind", kindText(v, kids.length)), " ", h("span.vpreview.v", preview)));
  const box = h("div.vkids");
  for (const c of kids) {
    const pv = prev === undefined ? undefined : prevKids.has(c.ckey) ? prevKids.get(c.ckey) : null;
    const changed = prev !== undefined && (pv === null || canon(pv) !== canon(c.value));
    const row = h("div.vkid", { class: [v.t === "set" ? "set-elem" : "", v.t === "seq" ? "seq-elem" : "", v.t === "record" ? "rec-elem" : "", changed ? "changed" : ""].join(" ") });
    if (v.t === "fn") row.append(h("span.vkey.v", renderInline(c.key)));
    else if (v.t === "seq") row.append(h("span.vkey.v.vidx", notation === "tla" ? c.key : `item ${c.key}`));
    else if (v.t === "record") row.append(h("span.vkey.v.vfield", c.key));
    else if (v.t === "set" && notation !== "tla") row.append(h("span.vbullet", "•"));
    const childPrev = prev === undefined || pv === null ? undefined : pv;
    row.append(renderValue(c.value, childPrev, { depth: depth + 1, inlineMax }));
    box.append(row);
  }
  details.append(box);
  return details;
}

/** Names of variables whose value differs between two value maps. */
export function changedVars(prev, cur) {
  if (!prev) return [];
  const names = new Set([...Object.keys(prev || {}), ...Object.keys(cur || {})]);
  return [...names].filter((n) => canon(prev[n]) !== canon(cur[n])).sort();
}

/** Type text that may only wrap after ", " or " | " (never inside a word or a "(0..n)" range). */
function typeText(t) {
  return String(t).split(/(?<=, | \| )/).map((part) => part.replace(/ (?!$)/g, "\u00a0"));
}

function typeContent(name, value) {
  const t = typeProvider ? typeProvider(name) : null;
  const inferred = () => h("span.inferred", { title: "inferred from the current value" }, value !== undefined ? typeText(valueType(value)) : "—");
  if (notation === "tla") return { el: t && t.tla ? h("code", typeText(t.tla)) : inferred() };
  if (t && t.tag) return { el: h("span", typeText(t.tag)), title: t.tla ? `declared in the spec: ${t.tla}` : "declared in the spec's type invariant" };
  return { el: inferred() };
}

/** Type cell: the declared type (from the spec's type invariant) or the inferred one. */
export function typeCell(name, value) {
  const c = typeContent(name, value);
  return h("td.vtype", { title: c.title }, c.el);
}

/**
 * Variable table: Variable | Type | Value  (or Variable | Type | Before | After).
 * opts: {prev, order, onlyChanged, showPrev}
 */
export function renderVarTable(values, opts = {}) {
  const { prev = null, order = null, onlyChanged = false, showPrev = !!prev } = opts;
  const names = order && order.length ? [...order, ...Object.keys(values).filter((n) => !order.includes(n)).sort()] : Object.keys(values).sort();
  const changed = new Set(changedVars(prev, values));
  const table = h("table.vtable");
  const wrap = h("div.vtable-wrap", table);
  table.append(h("thead", h("tr", h("th", "Variable"), h("th.vtype-h", "Type"), showPrev ? h("th", "Before") : null, h("th", showPrev ? "After" : "Value"))));
  const body = h("tbody");
  let shown = 0;
  for (const n of names) {
    if (!(n in values)) continue;
    const isChanged = changed.has(n);
    if (onlyChanged && !isChanged) continue;
    shown++;
    body.append(
      h(
        "tr",
        { class: isChanged ? "changed" : "" },
        h("td.var", h("span.vname", n), (() => { const c = typeContent(n, values[n]); return h("div.vtype-under", { title: c.title }, c.el); })()),
        typeCell(n, values[n]),
        showPrev ? h("td.prev", prev && n in prev ? renderValue(prev[n]) : h("span.vempty", "—")) : null,
        h("td", renderValue(values[n], isChanged && prev ? prev[n] : undefined)),
      ),
    );
  }
  if (!shown) body.append(h("tr", h("td.muted", { colSpan: showPrev ? 4 : 3 }, onlyChanged ? "No variable changed (stuttering step)." : "No variables.")));
  table.append(body);
  return wrap;
}

/** Compact one-line description of a state (for graph node labels). */
export function shortState(values, max = 48) {
  const parts = Object.keys(values).sort().map((k) => `${k}=${formatValue(values[k])}`);
  const s = parts.join(", ");
  return s.length > max ? s.slice(0, max - 1) + "…" : s;
}
