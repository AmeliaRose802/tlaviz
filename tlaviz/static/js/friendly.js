// Friendly (developer-style) display of TLA+ values: a port of tlaviz/friendly.py.
// Both are tested against tests/fixtures/friendly_cases.json - keep them in sync.
//   [a, b] list · {a, b} set · { k → v } map · { field: value } record · Get { key: k1 } variant
export const MODEL_VALUE_HINT = "a named value from the model setup (like an enum constant)";
export const DISCRIMINATORS = ["type", "kind", "op", "tag", "variant"];
const VARIANT_NAME = /^[A-Za-z_][A-Za-z0-9_-]*$/;

function tag(v) {
  if (v && typeof v === "object" && !Array.isArray(v) && "t" in v) return [v.t, v.v];
  return [null, v];
}

function str(s) {
  return JSON.stringify(String(s));
}

export function variant(fields) {
  const names = fields.map(([k]) => k);
  for (const d of DISCRIMINATORS) {
    const i = names.indexOf(d);
    if (i >= 0) {
      const [t, x] = tag(fields[i][1]);
      if (t === "str" && VARIANT_NAME.test(String(x))) return [String(x), fields.filter((f) => f[0] !== d)];
      return null;
    }
  }
  return null;
}

function items(v, ctx) {
  const [t, x] = tag(v);
  if (t === "seq") return ["list", x.map((e) => fmt(e, ctx, true)), "[", "]", "empty list"];
  if (t === "set") return ["set", x.map((e) => fmt(e, ctx, true)), "{", "}", "empty set"];
  if (t === "record") {
    const vr = variant(x);
    if (vr) return ["variant", vr[1].map(([k, e]) => `${k}: ${fmt(e, ctx, true)}`), vr[0] + " { ", " }", vr[0]];
    return ["record", x.map(([k, e]) => `${k}: ${fmt(e, ctx, true)}`), "{ ", " }", "empty record"];
  }
  if (t === "fn") return ["map", x.map(([k, e]) => `${fmt(k, ctx, true)} → ${fmt(e, ctx, true)}`), "{ ", " }", "empty map"];
  return null;
}

function fmt(v, ctx, nested) {
  const [t, x] = tag(v);
  if (t === null) return String(v);
  if (t === "int") return String(x);
  if (t === "bool") return x ? "true" : "false";
  if (t === "str") return str(x);
  if (t === "model" || t === "raw") return String(x);
  const c = items(v, ctx);
  if (!c) return String(x);
  const [kind, elems, op, cl, empty] = c;
  if (!elems.length) return empty;
  if (kind === "map" && elems.length === 1 && !nested) return elems[0];
  return op + elems.join(", ") + cl;
}

/** One-line friendly text for a tagged value (same rules as friendly.friendly_value). */
export function friendlyValue(v, { ctx = null, maxLen = null } = {}) {
  const text = fmt(v, ctx, false);
  if (maxLen === null || maxLen === undefined || text.length <= maxLen) return text;
  const c = items(v, ctx);
  if (!c) return text;
  const [, elems, op, cl] = c;
  if (elems.length <= 1) return text;
  const kept = [];
  for (let i = 0; i < elems.length; i++) {
    const rest = elems.length - i - 1;
    const cand = op + [...kept, elems[i]].join(", ") + (rest ? `, … (+${rest} more)` : "") + cl;
    if (cand.length > maxLen) break;
    kept.push(elems[i]);
  }
  const rest = elems.length - kept.length;
  if (rest === 0) return text;
  return op + [...kept, `… (+${rest} more)`].join(", ") + cl;
}

function escapeRe(s) {
  return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function unify(a, b) {
  if (a === b) return a;
  for (const [x, y] of [[a, b], [b, a]]) {
    if (x.includes("?") && new RegExp("^" + escapeRe(x).replace(/\\\?/g, ".+") + "$").test(y)) return y;
  }
  return "any";
}

function unifyAll(types) {
  if (!types.length) return "?";
  return types.slice(1).reduce((acc, t) => unify(acc, t), types[0]);
}

/** Developer-style type: number, string, List<string>, Map<Clients, number>, Set<…>, record. */
export function friendlyType(v, { ctx = null } = {}) {
  const [t, x] = tag(v);
  if (t === "int") return "number";
  if (t === "bool") return "boolean";
  if (t === "str") return "string";
  if (t === "model") return (ctx && ctx[String(x)]) || "name";
  if (t === "seq") return `List<${unifyAll(x.map((e) => friendlyType(e, { ctx })))}>`;
  if (t === "set") return `Set<${unifyAll(x.map((e) => friendlyType(e, { ctx })))}>`;
  if (t === "record") return "record";
  if (t === "fn") return `Map<${unifyAll(x.map(([k]) => friendlyType(k, { ctx })))}, ${unifyAll(x.map(([, e]) => friendlyType(e, { ctx })))}>`;
  return "any";
}

// -- step labels ---------------------------------------------------------------------------

const PLACEHOLDER = /\{([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)\}/g;

function lookup(args, path) {
  const parts = path.split(".");
  if (!(parts[0] in args)) throw new Error(path);
  let value = args[parts[0]];
  for (const f of parts.slice(1)) {
    const [t, x] = tag(value);
    if (t !== "record") throw new Error(path);
    const hit = x.find(([k]) => k === f);
    if (!hit) throw new Error(path);
    value = hit[1];
  }
  return value;
}

function templateText(value) {
  const [t, x] = tag(value);
  return t === "str" ? String(x) : friendlyValue(value);
}

/** Port of friendly.describe_step. args: {name: tagged value} in parameter order. */
export function describeStep(action, args, { ctx = null, template = null } = {}) {
  args = args || {};
  if (template) {
    try {
      return template.replace(PLACEHOLDER, (m, p) => templateText(lookup(args, p)));
    } catch { /* fall through to the default */ }
  }
  let entries = Object.entries(args);
  const parts = [];
  if (entries.length) {
    const [t, x] = tag(entries[0][1]);
    if (t === "model" && (ctx === null || String(x) in ctx)) {
      parts.push(String(x));
      entries = entries.slice(1);
    }
  }
  parts.push(action);
  if (entries.length) parts.push(entries.map(([k, v]) => `${k} = ${friendlyValue(v)}`).join(", "));
  return parts.join(" · ");
}
