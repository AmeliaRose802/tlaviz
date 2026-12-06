// "State graph" tab: every reachable state of the model as a readable card, arranged in columns
// ("lanes") by the model's main lifecycle variable, with the steps between states as labelled,
// colour-coded arrows.
//
// Every visual claim comes from data, never from guessing:
//   * states, steps, step parameters  -> TLC state graph (POST /api/graph, tlaviz.tlc.state_graph)
//   * lifecycle variable, deadlock setting, rule names, constraints -> the analysis IR (app.ir)
//   * which rule holds in which state -> TLC itself (POST /api/graph/rules, tlaviz.graph_rules)
// No TLA+ is evaluated in this file.
import { post, get } from "./api.js";
import { h, clear, fmtInt } from "./util.js";
import { canon, formatValue } from "./values.js";
import { createDiagram } from "./markdown.js";
import { renderProse, refChip, openPopover, plainText } from "./prose.js";

const SVGNS = "http://www.w3.org/2000/svg";
// Mid-tone colours that stay readable on the light and the dark theme.
const PALETTE = ["#6366f1", "#0ea5e9", "#f59e0b", "#10b981", "#ec4899", "#8b5cf6", "#ef4444", "#14b8a6", "#eab308", "#3b82f6", "#a855f7", "#84cc16", "#f43f5e", "#06b6d4"];
const MAX_DRAW = 150; // above this many states the full drawing is replaced by a summary
const MAX_FORCE = 600; // "draw everything anyway" is offered up to this many states
const CARD_MIN_W = 190, CARD_MAX_W = 300, CARD_HARD_MAX_W = 640;
const PAD = 10, TITLE_H = 20, LINE_H = 16, BADGE_H = 18, BADGE_GAP = 5, INDENT = 14;
const LANE_GAP = 130, ROW_GAP = 18, SUBCOL_GAP = 24, HEAD_H = 50, MARGIN = 24;
const COLLAPSED_LINES = 3;
const READABLE_K = 0.7;
const LABELS_AUTO_MAX = 40; // more visible arrows than this: names only on the selected card's arrows // wrapped lines shown per variable before "N more lines"
const UNNAMED = "(unnamed step)";

// ------------------------------------------------------------------------------------ helpers

function s(tag, attrs = {}, ...kids) {
  const el = document.createElementNS(SVGNS, tag);
  for (const [k, v] of Object.entries(attrs)) if (v !== undefined && v !== null && v !== false) el.setAttribute(k, v);
  for (const k of kids) if (k !== null && k !== undefined && k !== false) el.append(k instanceof Node ? k : document.createTextNode(String(k)));
  return el;
}

const plural = (n, word, many = word + "s") => `${fmtInt(n)} ${n === 1 ? word : many}`;

/** Friendly text of a value; plain strings without quotes (for titles and headers). */
function plainValue(v) {
  if (v && typeof v === "object" && v.t === "str") return String(v.v);
  return formatValue(v);
}

let measureCtx = null;
function textWidth(text, font) {
  measureCtx ||= document.createElement("canvas").getContext("2d");
  measureCtx.font = font;
  return measureCtx.measureText(text).width;
}

function fonts() {
  const cs = getComputedStyle(document.documentElement);
  const mono = cs.getPropertyValue("--mono").trim() || "monospace";
  const sans = cs.getPropertyValue("--font").trim() || "sans-serif";
  return { mono: `12px ${mono}`, badge: `11px ${sans}`, title: `600 13px ${sans}`, label: `11.5px ${sans}`, note: `italic 11.5px ${sans}` };
}

/** Break `text` into lines no wider than `maxW`, only after ", " or a space (never inside a token). */
function wrapText(text, firstW, restW, font) {
  const tokens = String(text).split(/(?<=, |\s)/);
  const lines = [];
  let cur = "";
  for (const t of tokens) {
    const limit = lines.length ? restW : firstW;
    if (cur && textWidth(cur + t, font) > limit) {
      lines.push(cur);
      cur = t;
    } else cur += t;
  }
  if (cur || !lines.length) lines.push(cur);
  return lines.map((l, i) => (i < lines.length - 1 ? l.replace(/\s+$/, "") : l));
}

/** Step label: action name plus the step's parameter values when TLC reported them ("Write v1"). */
function stepLabel(e) {
  const action = e.action || UNNAMED;
  const args = e.args;
  if (!args || typeof args !== "object") return action;
  const vals = Array.isArray(args) ? args : Object.values(args);
  if (!vals.length) return action;
  return `${action} ${vals.map(plainValue).join(", ")}`;
}

function stepArgsText(e) {
  const args = e.args;
  if (!args || typeof args !== "object" || Array.isArray(args)) return "";
  return Object.entries(args).map(([k, v]) => `${k} = ${formatValue(v)}`).join(", ");
}

function allVariables(ir) {
  if (!ir || !ir.modules) return [];
  const mods = Object.values(ir.modules).sort((a, b) => (b.name === ir.root) - (a.name === ir.root));
  const out = [];
  for (const m of mods) for (const v of m.variables || []) { const n = typeof v === "string" ? v : v.name; if (n && !out.includes(n)) out.push(n); }
  return out;
}

/** Entry `key` (canonical text) of a function / record / sequence value, or undefined. */
function sliceEntry(v, keyCanon) {
  if (!v || typeof v !== "object") return undefined;
  if (v.t === "fn") { const hit = v.v.find(([k]) => canon(k) === keyCanon); return hit ? hit[1] : undefined; }
  if (v.t === "record") { const hit = v.v.find(([k]) => canon({ t: "str", v: k }) === keyCanon); return hit ? hit[1] : undefined; }
  if (v.t === "seq") { const k = JSON.parse(keyCanon); if (k && k.t === "int" && k.v >= 1 && k.v <= v.v.length) return v.v[k.v - 1]; }
  return undefined;
}

/** Keys of a keyed value (tagged), for "pc for 0" lane options. */
function sliceKeys(v) {
  if (!v || typeof v !== "object") return [];
  if (v.t === "fn") return v.v.map(([k]) => k);
  if (v.t === "record") return v.v.map(([k]) => ({ t: "str", v: k }));
  return [];
}

/** Exact per-variable differences between two states, keyed values split per key. */
export function diffStates(before, after, vars) {
  const rows = [];
  for (const name of vars) {
    const a = before[name], b = after[name];
    if (canon(a) === canon(b)) continue;
    if (a && b && a.t === b.t && (a.t === "fn" || a.t === "record")) {
      const key = (k) => (a.t === "fn" ? canon(k) : k);
      const ka = new Map(a.v.map(([k, x]) => [key(k), [k, x]]));
      const kb = new Map(b.v.map(([k, x]) => [key(k), [k, x]]));
      const keys = [...new Set([...ka.keys(), ...kb.keys()])];
      const sub = [];
      for (const k of keys) {
        const ea = ka.get(k), eb = kb.get(k);
        if (ea && eb && canon(ea[1]) === canon(eb[1])) continue;
        const kv = (ea || eb)[0];
        sub.push({ name, key: a.t === "fn" ? plainValue(kv) : kv, before: ea ? formatValue(ea[1]) : "(not there)", after: eb ? formatValue(eb[1]) : "(not there)" });
      }
      if (sub.length && sub.length <= 8) { rows.push(...sub); continue; }
    }
    if (a && b && a.t === "set" && b.t === "set") {
      const ca = new Set(a.v.map(canon)), cb = new Set(b.v.map(canon));
      const added = b.v.filter((x) => !ca.has(canon(x))).map(formatValue);
      const removed = a.v.filter((x) => !cb.has(canon(x))).map(formatValue);
      rows.push({ name, set: true, added, removed, before: formatValue(a), after: formatValue(b) });
      continue;
    }
    rows.push({ name, before: a === undefined ? "(not there)" : formatValue(a), after: b === undefined ? "(not there)" : formatValue(b) });
  }
  return rows;
}

function diffRowText(r) {
  const name = r.key !== undefined ? `${r.name} for ${r.key}` : r.name;
  if (r.set) {
    const parts = [];
    if (r.added.length) parts.push(`added ${r.added.join(", ")}`);
    if (r.removed.length) parts.push(`removed ${r.removed.join(", ")}`);
    return `${name}: ${parts.join("; ")}`;
  }
  return `${name}: ${r.before} → ${r.after}`;
}

// ------------------------------------------------------------------------------------ analysis

/** Everything derived from the graph once: adjacency, BFS order/parents, varying variables. */
export function analyseGraph(data, ir) {
  const nodes = data.nodes;
  const byId = new Map(nodes.map((n) => [n.id, n]));
  const outs = new Map(), ins = new Map(), loops = new Map();
  for (const n of nodes) { outs.set(n.id, []); ins.set(n.id, []); loops.set(n.id, []); }
  const edges = [];
  const seen = new Set();
  for (const e of data.edges) {
    if (!byId.has(e.source) || !byId.has(e.target)) continue;
    const label = stepLabel(e);
    const key = `${e.source}|${e.target}|${label}`;
    if (seen.has(key)) continue;
    seen.add(key);
    const ed = { source: e.source, target: e.target, action: e.action || UNNAMED, args: e.args || null, label, key, loop: e.source === e.target };
    edges.push(ed);
    if (ed.loop) loops.get(e.source).push(ed);
    else { outs.get(e.source).push(ed); ins.get(e.target).push(ed); }
  }
  // BFS from the start states (data order) -> display numbers, depth, "first reached from" parent.
  const depth = new Map(), parent = new Map(), parentEdge = new Map(), order = [];
  let q = nodes.filter((n) => n.initial).map((n) => n.id);
  for (const id of q) depth.set(id, 0);
  while (q.length) {
    const next = [];
    for (const id of q) {
      order.push(id);
      for (const e of outs.get(id)) {
        if (depth.has(e.target)) continue;
        depth.set(e.target, depth.get(id) + 1);
        parent.set(e.target, id);
        parentEdge.set(e.target, e);
        next.push(e.target);
      }
    }
    q = next;
  }
  for (const n of nodes) if (!depth.has(n.id)) { depth.set(n.id, null); order.push(n.id); }
  const num = new Map(order.map((id, i) => [id, i + 1]));

  const specVars = allVariables(ir);
  const present = new Set();
  for (const n of nodes) for (const k of Object.keys(n.values || {})) present.add(k);
  const vars = [...specVars.filter((v) => present.has(v)), ...[...present].filter((v) => !specVars.includes(v)).sort()];
  const canonCache = new Map();
  const canonOf = (id, v) => {
    let m = canonCache.get(id);
    if (!m) { m = new Map(); canonCache.set(id, m); }
    if (!m.has(v)) m.set(v, canon(byId.get(id).values[v]));
    return m.get(v);
  };
  const distinct = new Map(vars.map((v) => [v, new Set()]));
  for (const n of nodes) for (const v of vars) distinct.get(v).add(canonOf(n.id, v));
  const varying = vars.filter((v) => distinct.get(v).size > 1);
  const constant = vars.filter((v) => distinct.get(v).size <= 1);
  const changesOnStep = new Set();
  for (const e of edges) if (!e.loop) for (const v of varying) if (!changesOnStep.has(v) && canonOf(e.source, v) !== canonOf(e.target, v)) changesOnStep.add(v);

  const actions = [...new Set(edges.map((e) => e.action))].sort();
  const color = new Map(actions.map((a, i) => [a, PALETTE[i % PALETTE.length]]));
  const model = ir && ir.model ? ir.model : null;
  return {
    data, nodes, byId, outs, ins, loops, edges, depth, parent, parentEdge, order, num, vars, varying, constant,
    distinct, changesOnStep, canonOf, actions, color, model,
    stepEdges: edges.filter((e) => !e.loop),
    hasConstraints: !!(model && ((model.constraints || []).length || (model.action_constraints || []).length)),
  };
}

/** Lane options ("columns by ...") and the automatic choice, see module comment. */
export function laneOptions(an, ir) {
  const opts = [];
  const sms = (ir && ir.state_machines) || [];
  let auto = null;
  let indexedMachine = false;
  for (const sm of sms) {
    if (!an.vars.includes(sm.variable)) continue;
    if (!sm.indexed) {
      const o = { key: `var:${sm.variable}`, kind: "var", var: sm.variable, label: `${sm.variable} (the model's main state)` };
      opts.push(o);
      if (!auto && an.changesOnStep.has(sm.variable)) auto = o;
    } else {
      indexedMachine = true;
      const first = an.nodes.length ? an.nodes[0].values[sm.variable] : null;
      for (const k of sliceKeys(first)) {
        opts.push({ key: `slice:${sm.variable}:${canon(k)}`, kind: "slice", var: sm.variable, keyCanon: canon(k), keyText: plainValue(k), label: `${sm.variable} for ${plainValue(k)}` });
      }
    }
  }
  const small = an.varying.filter((v) => an.changesOnStep.has(v) && an.distinct.get(v).size >= 2 && an.distinct.get(v).size <= 8);
  for (const v of small) if (!opts.some((o) => o.key === `var:${v}`)) opts.push({ key: `var:${v}`, kind: "var", var: v, label: v });
  const depthOpt = { key: "depth", kind: "depth", label: "steps from the start" };
  opts.push(depthOpt);
  if (!auto && !indexedMachine && small.length) {
    const best = [...small].sort((a, b) => an.distinct.get(a).size - an.distinct.get(b).size || an.vars.indexOf(a) - an.vars.indexOf(b))[0];
    auto = opts.find((o) => o.key === `var:${best}`);
  }
  return { opts, auto: auto || depthOpt };
}

function laneDescription(opt) {
  if (opt.kind === "depth") return "how many steps they are from the start";
  return `the value of ${opt.kind === "slice" ? `${opt.var} for ${opt.keyText}` : opt.var}`;
}

function laneKeyOf(opt, an, id) {
  if (opt.kind === "depth") { const d = an.depth.get(id); return d === null ? "unreached" : `d${d}`; }
  const v = an.byId.get(id).values[opt.var];
  if (opt.kind === "var") return v === undefined ? "absent" : an.canonOf(id, opt.var);
  const x = sliceEntry(v, opt.keyCanon);
  return x === undefined ? "absent" : canon(x);
}

function laneValueOf(opt, an, id) {
  const v = an.byId.get(id).values[opt.var];
  return opt.kind === "var" ? v : sliceEntry(v, opt.keyCanon);
}

/** Lanes in order of first appearance in BFS from the start states. */
function buildLanes(opt, an, ids) {
  const lanes = new Map();
  for (const id of an.order) {
    if (!ids.has(id)) continue;
    const key = laneKeyOf(opt, an, id);
    if (!lanes.has(key)) {
      let head;
      if (opt.kind === "depth") {
        const d = an.depth.get(id);
        head = d === null ? "Not reached from a start state" : d === 0 ? "Start" : `After ${plural(d, "step")}`;
      } else {
        const val = laneValueOf(opt, an, id);
        const shown = val === undefined ? "(not there)" : plainValue(val);
        head = opt.kind === "var" ? `${opt.var}: ${shown}` : `${opt.var} for ${opt.keyText}: ${shown}`;
        lanes.set(key, { key, head, title: head, ids: [] });
      }
      if (!lanes.has(key)) lanes.set(key, { key, head, title: null, ids: [] });
    }
    lanes.get(key).ids.push(id);
  }
  return [...lanes.values()];
}

// ------------------------------------------------------------------------------------ layout

/** Deterministic layered layout: lanes are columns (given order); inside a lane cards are ordered
 *  by the barycenter of their neighbours in other lanes (3 alternating sweeps); very tall lanes
 *  are split into sub-columns. Returns {pos: Map id -> {x,y,w,h}, lanes: [{x,w,...}], width, height}. */
export function layoutCards(lanes, cards, edges) {
  const preds = new Map(), succs = new Map();
  for (const c of cards.values()) { preds.set(c.id, []); succs.set(c.id, []); }
  const laneOf = new Map();
  lanes.forEach((l, i) => l.ids.forEach((id) => laneOf.set(id, i)));
  for (const e of edges) {
    if (e.source === e.target || !cards.has(e.source) || !cards.has(e.target)) continue;
    succs.get(e.source).push(e.target);
    preds.get(e.target).push(e.source);
  }
  const total = cards.size;
  const rowsMax = Math.max(6, Math.ceil(Math.sqrt(total) * 1.4));
  const yc = new Map();
  const cols = lanes.map(() => []);
  const place = (li) => {
    const ids = lanes[li].ids;
    cols[li] = [];
    for (let i = 0; i < ids.length; i += rowsMax) cols[li].push(ids.slice(i, i + rowsMax));
    for (const col of cols[li]) {
      let y = MARGIN + HEAD_H;
      for (const id of col) { const c = cards.get(id); yc.set(id, y + c.h / 2); y += c.h + ROW_GAP; }
    }
  };
  lanes.forEach((_, i) => place(i));
  for (let sweep = 0; sweep < 3; sweep++) {
    const seq = lanes.map((_, i) => i);
    if (sweep % 2) seq.reverse();
    for (const li of seq) {
      const nb = sweep % 2 ? succs : preds;
      const ids = lanes[li].ids;
      const bary = new Map(ids.map((id, i) => {
        const ys = nb.get(id).filter((o) => laneOf.get(o) !== li).map((o) => yc.get(o));
        return [id, [ys.length ? ys.reduce((a, b) => a + b, 0) / ys.length : yc.get(id), i]];
      }));
      ids.sort((a, b) => bary.get(a)[0] - bary.get(b)[0] || bary.get(a)[1] - bary.get(b)[1]);
      place(li);
    }
  }
  const pos = new Map();
  let x = MARGIN;
  let height = 0;
  const laneBoxes = [];
  lanes.forEach((lane, li) => {
    const x0 = x;
    cols[li].forEach((col, ci) => {
      const w = Math.max(...col.map((id) => cards.get(id).w));
      let y = MARGIN + HEAD_H;
      for (const id of col) {
        const c = cards.get(id);
        pos.set(id, { x: x + (w - c.w) / 2, y, w: c.w, h: c.h, lane: li });
        y += c.h + ROW_GAP;
      }
      height = Math.max(height, y);
      x += w + (ci < cols[li].length - 1 ? SUBCOL_GAP : 0);
    });
    laneBoxes.push({ ...lane, x: x0, w: Math.max(x - x0, 160) });
    x = x0 + Math.max(x - x0, 160) + LANE_GAP;
  });
  return { pos, lanes: laneBoxes, width: x - LANE_GAP + MARGIN, height: height + MARGIN };
}

function bez(p0, p1, p2, p3, t) {
  const u = 1 - t;
  return u * u * u * p0 + 3 * u * u * t * p1 + 3 * u * t * t * p2 + t * t * t * p3;
}

/** Path (cubic) between two card boxes. Returns {d, mx, my} (label anchor). */
function routeEdge(a, b, nth) {
  const off = nth * 12;
  let p;
  if (b.x > a.x + a.w) { // forward
    const x1 = a.x + a.w, y1 = a.y + a.h / 2 + off, x2 = b.x, y2 = b.y + b.h / 2 + off;
    const dx = Math.max(40, (x2 - x1) / 2);
    p = [x1, y1, x1 + dx, y1, x2 - dx, y2, x2, y2];
  } else if (b.x + b.w < a.x) { // backward: leave at the bottom, arrive at the bottom
    const x1 = a.x + a.w / 2 + off, y1 = a.y + a.h, x2 = b.x + b.w / 2 + off, y2 = b.y + b.h;
    const low = Math.max(y1, y2) + 40 + Math.min(120, Math.abs(x1 - x2) * 0.08) + off;
    p = [x1, y1, x1, low, x2, low, x2, y2];
  } else { // same column: arc on the right
    const x1 = a.x + a.w, y1 = a.y + a.h / 2 + off, x2 = b.x + b.w, y2 = b.y + b.h / 2 + off;
    const right = Math.max(x1, x2) + 36 + Math.min(80, Math.abs(y1 - y2) * 0.15) + off;
    p = [x1, y1, right, y1, right, y2, x2, y2];
  }
  const [x0, y0, cx1, cy1, cx2, cy2, x3, y3] = p;
  return { d: `M${x0},${y0} C${cx1},${cy1} ${cx2},${cy2} ${x3},${y3}`, mx: bez(x0, cx1, cx2, x3, 0.5), my: bez(y0, cy1, cy2, y3, 0.5) };
}

// ------------------------------------------------------------------------------------ view

export function createGraph(app, panel) {
  const st = {
    data: null, an: null, loading: false, error: null, lastKey: null,
    laneKey: null, changesOnly: localStorage.getItem("tlaviz.graph.changesOnly") === "1",
    showLoops: false, showLabels: null, hidden: new Set(), selected: null, expanded: new Set(),
    search: "", matchIdx: -1, rule: "", rulePart: 0, rules: null, rulesLoading: false, rulesError: null,
    mode: "auto", focusId: null, lifecycle: null,
    rs: null, rsKey: null, rsError: null, rsPromise: null, // /api/review/static (step & variable summaries)
  };
  let draw = null; // current drawing: {svg, viewport, cardEls, edgeEls, labelEls, pos, ...}

  // -- static chrome ------------------------------------------------------------------------
  const root = h("div.sg-root");
  const maxInput = h("input", { type: "number", min: 1, max: 200000, value: 2000, "aria-label": "Explore at most this many states", title: "Stop exploring after this many distinct states" });
  const loadBtn = h("button.btn.primary", { onclick: () => load() }, "Compute graph");
  const laneSel = h("select", { "aria-label": "Arrange columns by", onchange: () => { st.laneKey = laneSel.value; renderAll(); } });
  const changesChk = h("input", { type: "checkbox", checked: st.changesOnly, onchange: () => { st.changesOnly = changesChk.checked; localStorage.setItem("tlaviz.graph.changesOnly", st.changesOnly ? "1" : "0"); renderDrawing(); } });
  const labelsChk = h("input", { type: "checkbox", onchange: () => { st.showLabels = labelsChk.checked; applyHighlight(); } });
  const ruleSel = h("select", { "aria-label": "Show where a rule holds", onchange: () => { st.rule = ruleSel.value; st.rulePart = 0; loadRules(); renderAll(); } });
  const searchInput = h("input", { type: "search", placeholder: "Find a state… (e.g. phase: done)", "aria-label": "Find states by their values",
    oninput: () => { st.search = searchInput.value.trim().toLowerCase(); st.matchIdx = -1; onSearch(); },
    onkeydown: (ev) => { if (ev.key === "Enter") { ev.preventDefault(); jumpToMatch(ev.shiftKey ? -1 : 1); } } });
  const summary = h("span.sg-summary", { "aria-live": "polite" });
  const controls = h("div.sg-controls",
    h("label.field", "Explore at most", maxInput, "states"), loadBtn,
    h("label.field", "Columns by", laneSel),
    h("label.sg-check", { title: "Show only the values that changed compared to the state each card is first reached from" }, changesChk, "Only what changed on the way in"),
    h("label.sg-check", { title: "Off: step names appear on the arrows of the selected card only" }, labelsChk, "Step names on all arrows"),
    h("label.field", "Rule", ruleSel),
    searchInput, h("span.grow"), summary);
  const notices = h("div.sg-notices");
  const legend = h("div.sg-legend", { role: "region", "aria-label": "Legend" });
  const body = h("div.sg-body");
  root.append(controls, notices, legend, body);
  panel.append(root);

  // -- loading ------------------------------------------------------------------------------
  async function load() {
    if (!app.spec) return;
    st.loading = true; st.error = null;
    renderAll();
    const key = `${app.spec}|${app.cfg}`;
    try {
      const res = await post("/api/graph", { ...app.specParams(), max_states: Number(maxInput.value) || 2000 });
      if (`${app.spec}|${app.cfg}` !== key) return;
      st.data = res; st.lastKey = key;
      resetForData();
    } catch (e) {
      st.error = e.message; st.data = null; st.an = null;
    } finally {
      st.loading = false;
    }
    renderAll();
  }

  function resetForData() {
    st.selected = null; st.hidden = new Set(); st.expanded = new Set();
    st.rules = null; st.rulesError = null; st.mode = "auto"; st.focusId = null; st.lifecycle = null;
    st.an = st.data ? analyseGraph(st.data, app.ir) : null;
    if (st.rule) loadRules();
    loadExplanations();
  }

  async function loadRules() {
    if (!st.rule || !st.data || st.rules || st.rulesLoading) return;
    st.rulesLoading = true; st.rulesError = null;
    const key = st.lastKey;
    try {
      const res = await post("/api/graph/rules", { ...app.specParams(), max_states: st.data.max_states || Number(maxInput.value) || 2000 });
      if (key !== st.lastKey) return;
      st.rules = res;
    } catch (e) {
      st.rulesError = e.message;
    } finally {
      st.rulesLoading = false;
    }
    renderAll();
  }

  // -- derived ------------------------------------------------------------------------------
  function laneOpt() {
    const { opts, auto } = laneOptions(st.an, app.ir);
    return opts.find((o) => o.key === st.laneKey) || auto;
  }

  function finalBadge(id) {
    const an = st.an;
    if (an.outs.get(id).length || an.loops.get(id).length) return null;
    if (st.data.complete === false) return { text: "Not explored further", cls: "frontier", tip: "The exploration stopped before looking at what can happen next in this state." };
    if (an.hasConstraints) return { text: "No next step within the model's limits", cls: "final", tip: "Nothing can happen next inside this model. The model limits the explored states (CONSTRAINT / ACTION_CONSTRAINT), so steps leaving the limits are not shown." };
    if (!an.model) return { text: "Final - nothing can happen next", cls: "final", tip: "No step is possible from this state." };
    if (an.model.check_deadlock !== false) return { text: "Stuck (deadlock)", cls: "stuck", tip: "Nothing can happen next, and this model treats that as an error (deadlock checking is on)." };
    return { text: "Final (allowed by this model)", cls: "final", tip: "Nothing can happen next. This model turns deadlock checking off (CHECK_DEADLOCK FALSE), so ending here is allowed." };
  }

  function activeRule() {
    if (!st.rule || !st.rules || !st.rules.available) return null;
    const r = st.rules.rules.find((x) => x.name === st.rule);
    if (!r) return null;
    const part = r.antecedents && r.antecedents.length ? r.antecedents[Math.min(st.rulePart, r.antecedents.length - 1)] : null;
    return { rule: r, holds: new Set(r.holds), evaluated: new Set(st.rules.evaluated || []), ifTrue: part ? new Set(part.true) : null, part };
  }

  function nodeBadges(id, ruleInfo) {
    const an = st.an;
    const out = [];
    if (an.byId.get(id).initial) out.push({ text: "Start", cls: "start", tip: "A state the model can start in." });
    const fin = finalBadge(id);
    if (fin) out.push(fin);
    if (ruleInfo && !ruleInfo.evaluated.has(id)) out.push({ text: "rule not checked here", cls: "neutral", tip: `TLC did not evaluate ${st.rule} in this state.` });
    else if (ruleInfo) {
      if (ruleInfo.holds.has(id)) out.push({ text: "✓ rule holds", cls: "holds", tip: `TLC checked ${st.rule} in this state: it holds.` });
      else out.push({ text: "✗ rule broken here", cls: "broken", tip: `TLC checked ${st.rule} in this state: it is false.` });
      if (ruleInfo.ifTrue) out.push(ruleInfo.ifTrue.has(id) ? { text: "if-part true", cls: "ifpart", tip: "The selected 'if' part of the rule is true here, so the rule's 'then' part has to hold." } : { text: "if-part false", cls: "neutral", tip: "The selected 'if' part of the rule is false here." });
    }
    const loops = an.loops.get(id);
    if (st.showLoops && loops.length) out.push({ text: `${loops.length} ${loops.length === 1 ? "step changes" : "steps change"} nothing`, cls: "loops", tip: "Steps that leave this state unchanged: " + loops.map((e) => e.label).join(", "), loop: true });
    return out;
  }

  // -- cards --------------------------------------------------------------------------------
  function buildCard(id, opt, lane, f, ruleInfo) {
    const an = st.an;
    const n = an.byId.get(id);
    const par = an.parent.get(id);
    const title = lane.title !== null ? lane.title : `State #${an.num.get(id)}`;
    let vars = an.varying.filter((v) => !(opt.kind === "var" && v === opt.var));
    const changed = new Set(par ? an.varying.filter((v) => an.canonOf(id, v) !== an.canonOf(par, v)) : []);
    let note = null;
    if (st.changesOnly && par) {
      vars = vars.filter((v) => changed.has(v));
      note = `Changed since #${an.num.get(par)}${vars.length ? ":" : `: only ${opt.var}`}`;
    }
    const badges = nodeBadges(id, ruleInfo);
    // width: the widest single-line content, within [CARD_MIN_W, CARD_MAX_W]; wider only for a long token
    const natural = Math.max(textWidth(title, f.title) + 50, ...vars.map((v) => textWidth(`${v}: ${formatValue(n.values[v])}`, f.mono)));
    let w = Math.min(CARD_MAX_W, Math.max(CARD_MIN_W, natural + 2 * PAD));
    for (const v of vars) for (const tok of formatValue(n.values[v]).split(/(?<=, |\s)/)) w = Math.max(w, Math.min(CARD_HARD_MAX_W, textWidth(tok, f.mono) + 2 * PAD + INDENT));
    const inner = w - 2 * PAD;
    const groups = vars.map((v) => {
      const prefix = `${v}: `;
      const pw = textWidth(prefix, f.mono);
      const lines = wrapText(formatValue(n.values[v]), inner - pw, inner - INDENT, f.mono);
      return { name: v, prefix, pw, lines, changed: !st.changesOnly && changed.has(v) };
    });
    // badges wrap onto rows
    const brows = [[]];
    let bx = 0;
    for (const b of badges) {
      b.w = textWidth(b.text, f.badge) + 14;
      if (bx && bx + b.w > inner) { brows.push([]); bx = 0; }
      brows[brows.length - 1].push(b); bx += b.w + BADGE_GAP;
    }
    const expanded = st.expanded.has(id);
    let lineCount = 0;
    let hiddenLines = 0;
    for (const g of groups) {
      g.shown = expanded ? g.lines.length : Math.min(g.lines.length, COLLAPSED_LINES);
      hiddenLines += g.lines.length - g.shown;
      lineCount += g.shown;
    }
    const brCount = badges.length ? brows.length : 0;
    const hgt = PAD + TITLE_H + (brCount ? brCount * (BADGE_H + 4) : 0) + (note ? LINE_H : 0) + 6 + lineCount * LINE_H + (hiddenLines || expanded && groups.some((g) => g.lines.length > COLLAPSED_LINES) ? LINE_H : 0) + PAD - 4;
    const cls = [];
    if (n.initial) cls.push("start");
    for (const b of badges) if (["stuck", "frontier", "broken"].includes(b.cls)) cls.push(b.cls);
    return { id, kind: "state", title, num: lane.title !== null ? an.num.get(id) : null, w, h: Math.max(hgt, 44), groups, brows: brCount ? brows : [], note, hiddenLines, expanded, cls, loops: an.loops.get(id) };
  }

  function stateModel(ids) {
    const an = st.an;
    const opt = laneOpt();
    const lanes = buildLanes(opt, an, ids);
    const f = fonts();
    const ruleInfo = activeRule();
    const cards = new Map();
    for (const lane of lanes) for (const id of lane.ids) cards.set(id, buildCard(id, opt, lane, f, ruleInfo));
    const edges = an.stepEdges.filter((e) => ids.has(e.source) && ids.has(e.target));
    return { kind: "states", opt, lanes, cards, edges };
  }

  /** Projection of the loaded graph onto the lanes (exact for the loaded states). */
  function summaryModel() {
    const an = st.an;
    const opt = laneOpt();
    const all = new Set(an.nodes.map((n) => n.id));
    const lanes = buildLanes(opt, an, all);
    const laneOfId = new Map();
    for (const l of lanes) for (const id of l.ids) laneOfId.set(id, l.key);
    const f = fonts();
    const agg = new Map();
    const stay = new Map();
    for (const e of an.stepEdges) {
      const a = laneOfId.get(e.source), b = laneOfId.get(e.target);
      if (a === b) { stay.set(a, (stay.get(a) || 0) + 1); continue; }
      const k = `${a}|${b}|${e.action}`;
      if (!agg.has(k)) agg.set(k, { source: a, target: b, action: e.action, count: 0 });
      agg.get(k).count++;
    }
    const edges = [...agg.values()].map((e) => ({ ...e, label: `${e.action} (${plural(e.count, "step")})`, key: `${e.source}|${e.target}|${e.action}`, summary: true }));
    const cards = new Map();
    const slanes = lanes.map((l) => {
      const starts = l.ids.filter((id) => an.byId.get(id).initial).length;
      const finals = l.ids.filter((id) => finalBadge(id));
      const badges = [];
      if (starts) badges.push({ text: `${plural(starts, "start state")}`, cls: "start" });
      if (finals.length) { const b = finalBadge(finals[0]); badges.push({ text: `${fmtInt(finals.length)} × ${b.text}`, cls: b.cls, tip: b.tip }); }
      if (stay.get(l.key)) badges.push({ text: `${plural(stay.get(l.key), "step")} stay in this column`, cls: "neutral" });
      const inner = CARD_MAX_W - 2 * PAD;
      const brows = [[]];
      let bx = 0;
      for (const b of badges) { b.w = textWidth(b.text, f.badge) + 14; if (bx && bx + b.w > inner) { brows.push([]); bx = 0; } brows[brows.length - 1].push(b); bx += b.w + BADGE_GAP; }
      const groups = [{ name: "", prefix: "", pw: 0, lines: [`${plural(l.ids.length, "state")}`], shown: 1 }];
      const card = { id: `lane:${l.key}`, kind: "lane", laneKey: l.key, title: l.head, num: null, w: Math.max(CARD_MIN_W, Math.min(CARD_HARD_MAX_W, textWidth(l.head, f.title) + 2 * PAD + 10)), groups, brows: badges.length ? brows : [], note: null, hiddenLines: 0, cls: starts ? ["start"] : [], loops: [] };
      card.h = PAD + TITLE_H + (badges.length ? brows.length * (BADGE_H + 4) : 0) + 6 + LINE_H + PAD - 4;
      cards.set(card.id, card);
      return { key: card.id, head: "", title: null, ids: [card.id] };
    });
    for (const e of edges) { e.source = `lane:${e.source}`; e.target = `lane:${e.target}`; }
    return { kind: "summary", opt, lanes: slanes, cards, edges, stateLanes: lanes };
  }

  // -- top-level render ---------------------------------------------------------------------
  function renderAll() {
    loadBtn.disabled = st.loading || !app.spec;
    renderControls();
    renderNotices();
    renderDrawing();
  }

  function renderControls() {
    const an = st.an;
    clear(laneSel);
    if (an) {
      const { opts, auto } = laneOptions(an, app.ir);
      for (const o of opts) laneSel.append(h("option", { value: o.key }, o === auto ? `${o.label} (automatic)` : o.label));
      laneSel.value = (opts.find((o) => o.key === st.laneKey) || auto).key;
    }
    laneSel.disabled = !an;
    clear(ruleSel);
    const invs = (app.ir && app.ir.model && app.ir.model.invariants) || [];
    ruleSel.append(h("option", { value: "" }, invs.length ? "(none)" : app.ir ? "(the model checks no rules)" : "(waiting for analysis)"));
    for (const name of invs) ruleSel.append(h("option", { value: name }, name));
    ruleSel.value = invs.includes(st.rule) ? st.rule : "";
    ruleSel.disabled = !an || !invs.length;
    if (!an) { summary.textContent = ""; return; }
    const N = an.nodes.length, E = an.stepEdges.length;
    const atLeast = st.data.complete === false ? "at least " : "";
    summary.textContent = `${atLeast}${plural(N, "state")} · ${plural(E, "step")} between them${st.data.cached ? " · cached" : ""}`;
  }

  function banner(kind, icon, title, ...rest) {
    return h(`div.banner.${kind}`, h("span.banner-icon", icon), h("div", h("div.banner-title", title), ...rest));
  }

  function renderNotices() {
    clear(notices);
    const d = st.data;
    if (!d) return;
    if (d.complete === false) {
      notices.append(banner("warn", "✂", `Incomplete: only the first ${plural(d.nodes.length, "state")} were explored (limit ${fmtInt(d.max_states)})`,
        h("div.small", "This is not the whole model. States and steps beyond the limit are missing, and states at the edge are marked “Not explored further”. Raise the limit to see more.")));
    }
    const r = d.result;
    if (r && r.status && r.status !== "ok") notices.append(banner("info", "ℹ️", `The model checker reported: ${r.status.replace(/_/g, " ")}`, r.summary ? h("div.small", r.summary) : null));
    if (st.rule) {
      if (st.rulesLoading) notices.append(banner("info", h("span.spinner"), `Checking ${st.rule} in every state with TLC…`, h("div.small", "This runs the model checker once; the result is cached.")));
      else if (st.rulesError) notices.append(banner("err", "⚠", `Could not check ${st.rule} per state`, h("div.small", st.rulesError)));
      else if (st.rules && !st.rules.available) notices.append(banner("info", "ℹ️", "Rule overlay not available", h("div.small", st.rules.reason)));
      else if (st.rules) {
        const ri = activeRule();
        if (ri) {
          const ids = st.an.nodes.map((n) => n.id).filter((id) => ri.evaluated.has(id));
          const N = ids.length;
          const broken = ids.filter((id) => !ri.holds.has(id)).length;
          const missing = st.an.nodes.length - N;
          const extra = [];
          if (ri.rule.antecedents.length) {
            const sel = h("select", { "aria-label": "Which 'if' part to highlight", onchange: () => { st.rulePart = Number(sel.value); renderAll(); } },
              ri.rule.antecedents.map((a, i) => h("option", { value: i, selected: i === st.rulePart }, `if-part ${i + 1} of ${ri.rule.antecedents.length} (true in ${plural(a.true.length, "state")})`)));
            extra.push(h("div.small", "This rule has the shape “if … then …”. Highlight where ", sel, " is true: ",
              h("details", { style: { display: "inline-block" } }, h("summary", "show its TLA+ text"), h("code", ri.part.tla))));
          }
          notices.append(banner(broken ? "err" : "ok", broken ? "✗" : "✓",
            broken ? `${st.rule} is broken in ${fmtInt(broken)} of ${plural(N, "state")}` : `${st.rule} holds in all ${plural(N, "state")}`,
            h("div.small", missing ? `Evaluated by TLC; ${plural(missing, "state")} of this graph could not be matched and ${missing === 1 ? "is" : "are"} marked “not checked”.` : "Evaluated by TLC on every reachable state of this model."), ...extra));
        }
      }
    }
  }

  function chooseMode() {
    const N = st.an.nodes.length;
    if (st.mode === "focus" && st.focusId && st.an.byId.has(st.focusId)) return "focus";
    if (st.mode === "all" && N <= MAX_FORCE) return "all";
    return N > MAX_DRAW ? "summary" : "all";
  }

  function renderDrawing() {
    const keepView = draw && draw.modeKey === modeKey() ? { tx: draw.tx, ty: draw.ty, k: draw.k } : null;
    clear(body);
    clear(legend);
    draw = null;
    legend.hidden = true;
    if (!app.spec) { body.append(h("div.empty", h("div.big", "⬡"), "Select a spec first.")); return; }
    if (st.loading) { body.append(h("div.loading-overlay", h("span.spinner"), "Running TLC to find every reachable state…")); return; }
    if (st.error) { body.append(h("div.pad", h("div.error-box", st.error))); return; }
    if (!st.data) {
      body.append(h("div.empty", h("div.big", "⬡"),
        h("div", "See every state ", h("code", app.spec), " can reach, and the steps between them."),
        h("div.small.muted", "Each card is one state of the system; arrows are the steps that move it from one state to another."),
        h("button.btn.primary", { onclick: () => load() }, "Compute graph")));
      return;
    }
    if (!st.an) st.an = analyseGraph(st.data, app.ir);
    if (!st.an.nodes.length) { body.append(h("div.pad", h("div.error-box", "TLC reported no states for this model."))); return; }
    const mode = chooseMode();
    let model;
    if (mode === "summary") model = summaryModel();
    else if (mode === "focus") {
      const ids = new Set([st.focusId]);
      for (const e of st.an.outs.get(st.focusId)) ids.add(e.target);
      for (const e of st.an.ins.get(st.focusId)) ids.add(e.source);
      model = stateModel(ids);
    } else model = stateModel(new Set(st.an.nodes.map((n) => n.id)));
    renderLegend(model, mode);
    drawModel(model, mode, keepView);
  }

  function modeKey() {
    return `${chooseModeSafe()}|${st.focusId}|${st.laneKey}|${st.lastKey}`;
  }
  function chooseModeSafe() { return st.an ? chooseMode() : "none"; }

  // -- legend -------------------------------------------------------------------------------
  function renderLegend(model, mode) {
    clear(legend);
    legend.hidden = false;
    const an = st.an;
    const pill = (cls, text, tip) => h(`span.sg-pill.${cls}`, { title: tip || "" }, text);
    const g1 = h("span.sg-leg-group", h("span.sg-leg-title", "Cards:"), pill("start", "Start", "a state the model can start in"));
    const finals = new Map();
    for (const n of an.nodes) { const b = finalBadge(n.id); if (b) finals.set(b.text, b); }
    if (!finals.size && st.data.complete !== false) g1.append(pill("final", "No final states", "Something can always happen next"));
    for (const b of finals.values()) g1.append(pill(b.cls, b.text === "Stuck (deadlock)" ? "Stuck (deadlock) - nothing can happen next" : b.text === "Final (allowed by this model)" ? "Final - nothing can happen next (allowed by this model)" : b.text, b.tip));
    if (mode !== "summary" && !st.changesOnly) g1.append(pill("changed", "changed by the step into it", "Highlighted lines changed compared to the state the card is first reached from (#n in the card)"));
    if (an.constant.length) {
      g1.append(h("span", { style: { color: "var(--fg-muted)" } }, "Same in every state: ",
        an.constant.map((v, i) => [i ? "; " : "", h("code", `${v}: ${formatValue(an.byId.get(an.nodes[0].id).values[v])}`)])));
    }
    const g2 = h("span.sg-leg-group", h("span.sg-leg-title", "Steps:"));
    for (const a of an.actions) {
      const count = an.stepEdges.filter((e) => e.action === a).length;
      const on = !st.hidden.has(a);
      g2.append(h("span.sg-act", { class: on ? "" : "off" },
        h("button.sg-act-toggle", { type: "button", "aria-pressed": String(on), "aria-label": `${on ? "Hide" : "Show"} ${a} arrows`, title: `${on ? "Hide" : "Show"} ${a} arrows (Alt+click: show only this kind)`,
          onclick: (ev) => {
            if (ev.altKey) st.hidden = new Set(an.actions.filter((x) => x !== a));
            else if (st.hidden.has(a)) st.hidden.delete(a); else st.hidden.add(a);
            renderLegend(model, mode); applyHighlight();
          } }, h("span.sw", { style: { background: an.color.get(a) } })),
        stepNameButton(a), h("span.n", { title: `${count} arrows of this kind` }, String(count))));
    }
    if (st.hidden.size) g2.append(h("button.btn.sm", { onclick: () => { st.hidden.clear(); renderLegend(model, mode); applyHighlight(); } }, "Show all"));
    const loopsTotal = an.edges.filter((e) => e.loop).length;
    if (loopsTotal && mode !== "summary") {
      g2.append(h("label.sg-check", { title: "Steps that are possible but leave the state exactly as it was" },
        h("input", { type: "checkbox", checked: st.showLoops, onchange: (ev) => { st.showLoops = ev.target.checked; renderDrawing(); } }),
        `Show steps that change nothing (${fmtInt(loopsTotal)})`));
    }
    legend.append(g1, h("span.sg-sep"), g2);
  }

  // -- drawing ------------------------------------------------------------------------------
  function drawModel(model, mode, keepView) {
    const an = st.an;
    const L = layoutCards(model.lanes, model.cards, model.edges);
    const f = fonts();
    const svg = s("svg", { role: "group", "aria-label": mode === "summary" ? "Summary of the state graph" : "State graph", tabindex: 0 });
    const defs = s("defs");
    const markerId = (a) => `sg-arr-${an.actions.indexOf(a)}`;
    for (const a of an.actions) defs.append(s("marker", { id: markerId(a), viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto-start-reverse" }, s("path", { d: "M0,0 L10,5 L0,10 z", fill: an.color.get(a) })));
    svg.append(defs);
    const viewport = s("g");
    const laneLayer = s("g"), edgeLayer = s("g"), cardLayer = s("g"), labelLayer = s("g");
    viewport.append(laneLayer, edgeLayer, cardLayer, labelLayer);
    svg.append(viewport);

    if (model.kind !== "summary") {
      for (const lane of L.lanes) {
        laneLayer.append(s("rect", { class: "sg-lane-bg", x: lane.x - 10, y: MARGIN - 6, width: lane.w + 20, height: L.height - MARGIN, rx: 10 }));
        laneLayer.append(laneHead(lane, model.opt));
        laneLayer.append(s("text", { class: "sg-lane-sub", x: lane.x, y: MARGIN + 31 }, plural(lane.ids.length, "state")));
      }
    }

    // edges
    const edgeEls = [];
    const pairN = new Map();
    const placed = [];
    for (const e of model.edges) {
      const a = L.pos.get(e.source), b = L.pos.get(e.target);
      if (!a || !b) continue;
      const pk = `${e.source}|${e.target}`;
      const nth = pairN.get(pk) || 0;
      pairN.set(pk, nth + 1);
      const r = routeEdge(a, b, nth);
      const color = an.color.get(e.action);
      const path = s("path", { d: r.d, class: "sg-edge", stroke: color, "marker-end": `url(#${markerId(e.action)})` });
      const hit = s("path", { d: r.d, class: "sg-edge-hit" });
      edgeLayer.append(path, hit);
      // label pill, nudged down while it overlaps an earlier label
      const tw = textWidth(e.label, f.label) + 12, th = 17;
      let lx = r.mx - tw / 2, ly = r.my - th / 2;
      for (let i = 0; i < 12 && placed.some((p) => lx < p.x + p.w && lx + tw > p.x && ly < p.y + p.h && ly + th > p.y); i++) ly += th + 2;
      placed.push({ x: lx, y: ly, w: tw, h: th });
      const lab = s("g", { class: "sg-elabel", transform: `translate(${lx},${ly})`, tabindex: 0, role: "button", "aria-label": edgeAria(e) },
        s("rect", { width: tw, height: th, rx: 8, stroke: color }), s("text", { x: 6, y: 12.5 }, e.label));
      labelLayer.append(lab);
      const el = { e, path, hit, lab };
      edgeEls.push(el);
      for (const t of [hit, lab]) {
        t.addEventListener("click", (ev) => { ev.stopPropagation(); selectEdge(e); });
        t.addEventListener("mouseenter", (ev) => showTip(ev, e));
        t.addEventListener("mousemove", (ev) => moveTip(ev));
        t.addEventListener("mouseleave", hideTip);
      }
      lab.addEventListener("keydown", (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); selectEdge(e); } });
    }

    // cards
    const cardEls = new Map();
    for (const card of model.cards.values()) {
      const p = L.pos.get(card.id);
      const g = drawCard(card, p, f);
      cardLayer.append(g);
      cardEls.set(card.id, g);
      g.addEventListener("click", (ev) => { ev.stopPropagation(); selectCard(card); });
      g.addEventListener("keydown", (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); selectCard(card); } });
    }

    const tip = h("div.sg-tip", { hidden: true, role: "tooltip" });
    const side = h("aside.sg-side", { "aria-label": "Details" });
    const stage = h("div.sg-stage", svg, tip,
      h("div.sg-zoom", h("button.btn", { title: "Zoom in (+)", "aria-label": "Zoom in", onclick: () => zoomBy(1.25) }, "+"),
        h("button.btn", { title: "Zoom out (-)", "aria-label": "Zoom out", onclick: () => zoomBy(0.8) }, "−"),
        h("button.btn", { title: "Fit to view (0)", "aria-label": "Fit to view", onclick: () => fit(false) }, "⤢")),
      h("div.sg-hint", "drag to pan · wheel or +/- to zoom · click a card or an arrow"));
    body.append(stage, side);
    draw = { model, mode, svg, viewport, cardEls, edgeEls, pos: L.pos, width: L.width, height: L.height, tip, side, stage, tx: 0, ty: 0, k: 1, modeKey: modeKey() };

    const apply = () => viewport.setAttribute("transform", `translate(${draw.tx},${draw.ty}) scale(${draw.k})`);
    draw.apply = apply;
    const zoomAt = (fct, cx, cy) => {
      const nk = Math.min(Math.max(draw.k * fct, 0.05), 4);
      draw.tx = cx - ((cx - draw.tx) * nk) / draw.k;
      draw.ty = cy - ((cy - draw.ty) * nk) / draw.k;
      draw.k = nk;
      apply();
    };
    function zoomBy(fct) { const r = svg.getBoundingClientRect(); zoomAt(fct, r.width / 2, r.height / 2); }
    // readable=true (initial view): never shrink below READABLE_K; start at the top-left instead.
    function fit(readable = false) {
      const r = svg.getBoundingClientRect();
      if (!r.width) return;
      draw.fitted = true;
      draw.k = Math.min(r.width / (L.width + 20), r.height / (L.height + 20), 1.1);
      if (readable && draw.k < READABLE_K) {
        draw.k = READABLE_K;
        draw.tx = Math.max(10, (r.width - L.width * draw.k) / 2);
        draw.ty = Math.max(10, (r.height - L.height * draw.k) / 2);
      } else {
        draw.tx = (r.width - L.width * draw.k) / 2;
        draw.ty = (r.height - L.height * draw.k) / 2;
      }
      apply();
    }
    draw.fit = fit;
    draw.zoomBy = zoomBy;
    svg.addEventListener("wheel", (ev) => { ev.preventDefault(); const r = svg.getBoundingClientRect(); zoomAt(Math.exp(-ev.deltaY * 0.0015), ev.clientX - r.left, ev.clientY - r.top); }, { passive: false });
    let drag = null;
    svg.addEventListener("pointerdown", (ev) => {
      if (ev.target.closest(".sg-card, .sg-elabel, .sg-edge-hit, .sg-lane-var")) return;
      drag = { x: ev.clientX, y: ev.clientY, tx: draw.tx, ty: draw.ty, moved: false };
      svg.setPointerCapture(ev.pointerId); svg.classList.add("dragging");
    });
    svg.addEventListener("pointermove", (ev) => {
      if (!drag) return;
      draw.tx = drag.tx + ev.clientX - drag.x; draw.ty = drag.ty + ev.clientY - drag.y;
      drag.moved = drag.moved || Math.abs(ev.clientX - drag.x) + Math.abs(ev.clientY - drag.y) > 3;
      apply();
    });
    svg.addEventListener("pointerup", () => { if (drag && !drag.moved) { st.selected = null; renderSide(); applyHighlight(); } drag = null; svg.classList.remove("dragging"); });
    svg.addEventListener("keydown", (ev) => {
      if (ev.target !== svg) return;
      const step = 60;
      if (ev.key === "+" || ev.key === "=") zoomBy(1.25);
      else if (ev.key === "-") zoomBy(0.8);
      else if (ev.key === "0") fit(false);
      else if (ev.key === "ArrowLeft") { draw.tx += step; apply(); }
      else if (ev.key === "ArrowRight") { draw.tx -= step; apply(); }
      else if (ev.key === "ArrowUp") { draw.ty += step; apply(); }
      else if (ev.key === "ArrowDown") { draw.ty -= step; apply(); }
      else return;
      ev.preventDefault();
    });
    if (keepView) { draw.tx = keepView.tx; draw.ty = keepView.ty; draw.k = keepView.k; draw.fitted = true; apply(); }
    else requestAnimationFrame(() => draw && draw.svg === svg && fit(true));
    renderSide();
    applyHighlight();
  }

  function drawCard(card, p, f) {
    const cls = ["sg-card", ...card.cls].join(" ");
    const aria = cardAria(card);
    const g = s("g", { class: cls, transform: `translate(${p.x},${p.y})`, tabindex: 0, role: "button", "aria-label": aria });
    g.append(s("rect", { class: "box", width: card.w, height: card.h, rx: 8 }));
    g.append(s("title", {}, aria));
    let y = PAD + 14;
    g.append(s("text", { class: "title", x: PAD, y }, card.title));
    if (card.num) g.append(s("text", { class: "num", x: card.w - PAD, y, "text-anchor": "end" }, `#${card.num}`));
    y += TITLE_H - 14;
    for (const row of card.brows) {
      let x = PAD;
      for (const b of row) {
        g.append(s("g", { class: `sg-badge ${b.cls}`, transform: `translate(${x},${y})` }, s("rect", { width: b.w, height: BADGE_H, rx: 9 }), s("text", { x: 7, y: 12.5 }, b.text), b.tip ? s("title", {}, b.tip) : null));
        x += b.w + BADGE_GAP;
      }
      y += BADGE_H + 4;
    }
    if (card.loops && card.loops.length && st.showLoops) {
      // compact self-loop glyph on the top-right corner
      const lx = card.w - 18;
      const color = st.an.color.get(card.loops[0].action);
      g.append(s("path", { class: "sg-loop", d: `M${lx - 8},0 C${lx - 10},-18 ${lx + 10},-18 ${lx + 8},0`, stroke: color, "marker-end": `url(#sg-arr-${st.an.actions.indexOf(card.loops[0].action)})` }));
    }
    y += 4;
    if (card.note) { g.append(s("text", { class: "note", x: PAD, y: y + 11 }, card.note)); y += LINE_H; }
    for (const grp of card.groups) {
      const top = y;
      grp.lines.slice(0, grp.shown).forEach((line, i) => {
        const t = s("text", { x: PAD + (i ? INDENT : 0), y: y + 12 });
        if (!i && grp.prefix) t.append(s("tspan", { class: "k" }, grp.prefix));
        t.append(s("tspan", { class: "v" }, line));
        g.append(t);
        y += LINE_H;
      });
      if (grp.changed) g.insertBefore(s("rect", { class: "chg", x: PAD - 4, y: top + 1, width: card.w - 2 * PAD + 8, height: y - top, rx: 3 }), g.children[1]);
    }
    if (card.hiddenLines || card.expanded) {
      const more = s("text", { class: "more", x: PAD, y: y + 12, tabindex: -1 }, card.expanded ? "show less" : `+ ${plural(card.hiddenLines, "more line")} (click here to expand)`);
      more.addEventListener("click", (ev) => {
        ev.stopPropagation();
        if (st.expanded.has(card.id)) st.expanded.delete(card.id); else st.expanded.add(card.id);
        renderDrawing();
      });
      g.append(more);
    }
    return g;
  }

  function cardAria(card) {
    if (card.kind === "lane") return `${card.title}: ${card.groups[0].lines[0]}. ${card.brows.flat().map((b) => b.text).join(". ")}`;
    const n = st.an.byId.get(card.id);
    const vals = st.an.vars.map((v) => `${v}: ${formatValue(n.values[v])}`).join("; ");
    return `State #${card.num}. ${card.brows.flat().map((b) => b.text).join(". ")}${card.brows.length ? ". " : ""}${vals}`;
  }

  function edgeAria(e) {
    if (e.summary) return `${e.label}`;
    return `Step ${e.label} from state #${st.an.num.get(e.source)} to state #${st.an.num.get(e.target)}`;
  }

  // -- tooltip ------------------------------------------------------------------------------
  function showTip(ev, e) {
    if (!draw) return;
    const tip = draw.tip;
    clear(tip);
    if (e.summary) {
      tip.append(h("div.t", e.label));
    } else {
      const an = st.an;
      const rows = diffStates(an.byId.get(e.source).values, an.byId.get(e.target).values, an.vars);
      tip.append(h("div.t", `${e.label}: #${an.num.get(e.source)} → #${an.num.get(e.target)}`));
      const one = stepOneLiner(e.action);
      if (one) tip.append(h("div.sg-tip-what", one));
      for (const r of rows.slice(0, 10)) tip.append(h("div", { style: { fontFamily: "var(--mono)" } }, diffRowText(r)));
      if (rows.length > 10) tip.append(h("div.small.muted", `… ${rows.length - 10} more (click the step)`));
    }
    tip.hidden = false;
    moveTip(ev);
  }
  function moveTip(ev) {
    if (!draw || draw.tip.hidden) return;
    const r = draw.stage.getBoundingClientRect();
    const x = Math.min(ev.clientX - r.left + 14, r.width - draw.tip.offsetWidth - 8);
    const y = Math.min(ev.clientY - r.top + 14, r.height - draw.tip.offsetHeight - 8);
    draw.tip.style.left = `${Math.max(4, x)}px`; draw.tip.style.top = `${Math.max(4, y)}px`;
  }
  function hideTip() { if (draw) draw.tip.hidden = true; }

  // -- selection & highlighting -------------------------------------------------------------
  function selectCard(card) {
    st.selected = card.kind === "lane" ? { kind: "lane", id: card.id, laneKey: card.laneKey } : { kind: "node", id: card.id };
    renderSide(); applyHighlight();
  }
  function selectEdge(e) { st.selected = { kind: "edge", e }; renderSide(); applyHighlight(); }
  function selectNode(id, center = true) {
    if (!draw || !draw.pos.has(id)) { st.mode = "focus"; st.focusId = id; st.selected = { kind: "node", id }; renderDrawing(); requestAnimationFrame(() => centerOn(id)); return; }
    st.selected = { kind: "node", id };
    renderSide(); applyHighlight();
    if (center) centerOn(id);
  }
  function centerOn(id) {
    if (!draw) return;
    const p = draw.pos.get(id);
    const r = draw.svg.getBoundingClientRect();
    if (!p || !r.width) return;
    draw.k = Math.max(draw.k, 0.8);
    draw.tx = r.width / 2 - (p.x + p.w / 2) * draw.k;
    draw.ty = r.height / 2 - (p.y + p.h / 2) * draw.k;
    draw.apply();
  }

  function matches(id) {
    if (!st.search) return false;
    const an = st.an;
    const n = an.byId.get(id);
    const text = `#${an.num.get(id)}\n` + an.vars.map((v) => `${v}: ${plainValue(n.values[v])}\n${v}: ${formatValue(n.values[v])}`).join("\n");
    return text.toLowerCase().includes(st.search);
  }

  function applyHighlight() {
    if (!draw) return;
    const sel = st.selected;
    const nodeSel = sel && sel.kind === "node" ? sel.id : sel && sel.kind === "lane" ? sel.id : null;
    const edgeSel = sel && sel.kind === "edge" ? sel.e.key : null;
    const neighbors = new Set();
    let visibleCount = 0;
    for (const el of draw.edgeEls) if (!st.hidden.has(el.e.action)) visibleCount++;
    const labelsAll = st.showLabels === null ? visibleCount <= LABELS_AUTO_MAX : st.showLabels;
    labelsChk.checked = labelsAll;
    for (const el of draw.edgeEls) {
      const hidden = st.hidden.has(el.e.action);
      const incident = nodeSel !== null && (el.e.source === nodeSel || el.e.target === nodeSel);
      const isSel = edgeSel === el.e.key;
      if (incident && !hidden) { neighbors.add(el.e.source); neighbors.add(el.e.target); }
      const focus = incident || isSel;
      const dim = (nodeSel !== null || edgeSel !== null) && !focus;
      for (const x of [el.path, el.hit]) x.style.display = hidden ? "none" : "";
      el.path.classList.toggle("hl", focus);
      el.path.classList.toggle("dim", dim);
      el.lab.style.display = hidden || !(labelsAll || focus) ? "none" : "";
      el.lab.classList.toggle("dim", dim);
      el.lab.classList.toggle("sel", isSel);
    }
    const isStates = draw.model.kind !== "summary";
    for (const [id, g] of draw.cardEls) {
      const m = isStates && matches(id);
      g.classList.toggle("selected", id === nodeSel || (edgeSel && (sel.e.source === id || sel.e.target === id)));
      g.classList.toggle("neighbor", nodeSel !== null && id !== nodeSel && neighbors.has(id));
      g.classList.toggle("match", !!m);
      const dimSel = nodeSel !== null ? id !== nodeSel && !neighbors.has(id) : edgeSel !== null ? sel.e.source !== id && sel.e.target !== id : false;
      g.classList.toggle("dim", dimSel || (isStates && !!st.search && !m));
    }
  }

  // -- search -------------------------------------------------------------------------------
  function matchIds() {
    if (!st.an || !st.search) return [];
    return st.an.order.filter((id) => matches(id));
  }
  function onSearch() {
    if (!draw) return;
    if (draw.model.kind === "summary" || draw.mode === "focus") renderSide();
    applyHighlight();
  }
  function jumpToMatch(dir) {
    const ids = matchIds();
    if (!ids.length) return;
    st.matchIdx = (st.matchIdx + dir + ids.length) % ids.length;
    selectNode(ids[st.matchIdx]);
  }

  // -- side panel ---------------------------------------------------------------------------
  function stepButton(e, other, dir) {
    const an = st.an;
    const args = e.label.slice(e.action.length);
    return h("div.sg-step-row",
      h("span.sw", { style: { background: an.color.get(e.action) } }),
      stepNameButton(e.action), args ? h("span", args) : null,
      h("button.sg-go", { type: "button", onclick: () => selectNode(other), title: `Go to state #${an.num.get(other)}` },
        dir === "out" ? `→ #${an.num.get(other)}` : `from #${an.num.get(other)}`));
  }

  // -- step / variable explanations (from /api/review/static: ActionSummary, VariableSummary) --
  function loadExplanations() {
    const key = `${app.spec}|${app.cfg}`;
    if (!app.spec) return Promise.resolve();
    if (st.rsKey === key) return st.rsPromise;
    st.rsKey = key; st.rs = null; st.rsError = null;
    st.rsPromise = post("/api/review/static", app.specParams())
      .then((d) => { if (st.rsKey === key) { st.rs = d; if (draw) { renderLegend(draw.model, draw.mode); renderSide(); } } })
      .catch((e) => { if (st.rsKey === key) st.rsError = e.message; });
    return st.rsPromise;
  }

  const proseCtx = {
    onRef(kind, name, chip) {
      if (kind === "action" || (st.rs && st.rs.actions && st.rs.actions[name])) openStep(name, chip);
      else if (kind === "var") openVariable(name, chip);
      else if (app.views.review && app.views.review.openRef) app.views.review.openRef(kind, name, chip);
    },
  };

  function defDoc(name) {
    const d = app.definitionIndex().get(name);
    return d && d.def && d.def.doc ? d.def.doc : null;
  }

  function authorNote(text) {
    return h("div.sg-author", h("div.sg-author-tag", "Written by the spec author, not verified"), h("p", String(text).replace(/\s*\n\s*/g, " ")));
  }

  /** One plain line for hover tooltips: the author's first sentence or When … · Then …. */
  function stepOneLiner(name) {
    const a = st.rs && st.rs.actions ? st.rs.actions[name] : null;
    if (!a) return null;
    if (defDoc(name) && a.summary) return `${plainText(a.summary.text)} (author's comment)`;
    const when = (a.when || []).map((p) => plainText(p.text)).join(" and ");
    const then = [...(a.then || []).map((e) => plainText(e.prose.text)), ...(a.other || []).map((p) => plainText(p.text))].join(", ");
    return [when ? `When ${when}` : "Always allowed", then ? `Then ${then}` : "Nothing changes"].join(" · ");
  }

  function reviewLink(kind, name) {
    return h("button.btn.sm", { type: "button", onclick: () => {
      document.querySelector(".popover .btn[aria-label=Close]")?.click();
      app.setTab("review");
      const id = `rv-${kind}-${String(name).replace(/[^\w-]/g, "_")}`; // review.js domId
      let tries = 0;
      const find = () => {
        const el = document.getElementById(id);
        if (el) { el.scrollIntoView({ block: "start", behavior: "smooth" }); el.classList.add("sg-flash"); setTimeout(() => el.classList.remove("sg-flash"), 1600); }
        else if (tries++ < 40) setTimeout(find, 150);
      };
      find();
    } }, "See full card in Review →");
  }

  function stepBody(name) {
    const a = st.rs && st.rs.actions ? st.rs.actions[name] : null;
    if (!a) {
      return h("div", h("p.muted", st.rs ? "No plain-English summary is available for this step." : st.rsError ? `Could not load the step summaries: ${st.rsError}` : "Loading the step summary…"),
        st.rs ? null : h("p.small.muted", "Close and reopen in a moment."));
    }
    const doc = defDoc(name);
    const box = h("div.when-then.sg-explain");
    if (doc) box.append(authorNote(doc));
    else if (a.summary) box.append(h("div.act-summary", renderProse(a.summary, proseCtx)));
    if (a.quantifiers && a.quantifiers.length) box.append(h("div.wt-row", h("div.wt-label", "For"), h("div.wt-items", a.quantifiers.map((q) => renderProse(q, proseCtx)))));
    box.append(h("div.wt-row", h("div.wt-label.when", "When"), h("div.wt-items", a.when && a.when.length ? a.when.map((p) => renderProse(p, proseCtx)) : h("span.muted", "always allowed (no conditions)"))));
    box.append(h("div.wt-row", h("div.wt-label.then", "Then"), h("div.wt-items",
      (a.then || []).map((e) => renderProse(e.prose, proseCtx)),
      (a.other || []).map((p) => renderProse(p, proseCtx)),
      !(a.then || []).length && !(a.other || []).length ? h("span.muted", "nothing changes") : null)));
    // "Nothing else changes" only when every variable is accounted for (changed or explicitly unchanged).
    const vars = st.an ? st.an.vars : [];
    const covered = new Set([...(a.then || []).map((e) => e.variable), ...(a.unchanged || [])]);
    const unchanged = a.unchanged || [];
    if (!(a.other || []).length && !a.uncertain && vars.length && vars.every((v) => covered.has(v)) && unchanged.length) {
      box.append(h("div.wt-row.keeps", h("div.wt-label", "Keeps"), h("div.wt-items", h("span", "Nothing else changes"))));
    } else if (unchanged.length) {
      box.append(h("div.wt-row.keeps", h("div.wt-label", "Keeps"), h("div.wt-items", h("span.chips", unchanged.map((v) => refChip("var", v, proseCtx))), h("span.muted", " unchanged"))));
    }
    if (a.uncertain) box.append(h("p.warn-text.small", "Parts of this step could not be fully analysed; check the TLA+ in Review."));
    return h("div", box, h("div.row.sg-pop-foot", reviewLink("act", name)));
  }

  async function openStep(name, anchor) {
    if (!st.rs) await loadExplanations();
    const a = st.rs && st.rs.actions ? st.rs.actions[name] : null;
    const title = a && a.params && a.params.length ? `Step “${name}” (${a.params.join(", ")})` : `Step “${name}”`;
    openPopover(anchor, title, () => stepBody(name));
  }

  function variableBody(name) {
    const v = st.rs && st.rs.variables ? st.rs.variables[name] : null;
    if (!v) return h("p.muted", st.rs ? "No summary is available for this variable." : "Loading…");
    return h("div",
      v.doc ? authorNote(v.doc) : null,
      h("div.kv",
        v.type_prose ? [h("div.k", "Holds"), h("div.v", renderProse(v.type_prose, proseCtx))] : v.type_tag ? [h("div.k", "Type"), h("div.v", h("code", v.type_tag))] : null,
        v.initial ? [h("div.k", "Starts as"), h("div.v", renderProse(v.initial, proseCtx))] : null,
        [h("div.k", "Changed by"), h("div.v", v.modified_by && v.modified_by.length ? v.modified_by.map((a) => refChip("action", a, proseCtx)) : h("span.muted", "no step (it never changes)"))],
        v.constrained_by && v.constrained_by.length ? [h("div.k", "Rules about it"), h("div.v", v.constrained_by.map((r) => refChip("def", r, proseCtx)))] : null),
      h("div.row.sg-pop-foot", reviewLink("var", name)));
  }

  async function openVariable(name, anchor) {
    if (!st.rs) await loadExplanations();
    openPopover(anchor, `State variable “${name}”`, () => variableBody(name));
  }

  function stepNameButton(name) {
    const one = stepOneLiner(name);
    return h("button.sg-name", { type: "button", title: `${one ? one + " — " : ""}click to explain this step`, "aria-label": `Explain step ${name}`,
      onclick: (ev) => { ev.stopPropagation(); openStep(name, ev.currentTarget); } }, name);
  }

  /** Lane header; the variable name opens its explanation. */
  function laneHead(lane, opt) {
    const text = s("text", { class: "sg-lane-head", x: lane.x, y: MARGIN + 14 });
    if (!opt || opt.kind === "depth" || !lane.head.startsWith(opt.var)) { text.append(lane.head); return text; }
    const v = s("tspan", { class: "sg-lane-var" }, opt.var);
    text.append(v, lane.head.slice(opt.var.length));
    const g = s("g", { class: "sg-lane-var", tabindex: 0, role: "button", "aria-label": `Explain variable ${opt.var}` }, text, s("title", {}, `${opt.var}: click to explain this variable`));
    const open = (ev) => { ev.stopPropagation(); openVariable(opt.var, g); };
    g.addEventListener("click", open);
    g.addEventListener("keydown", (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); open(ev); } });
    return g;
  }

  function diffTable(rows) {
    if (!rows.length) return h("p.small.muted", "Nothing changes.");
    return h("table.sg-diff", h("thead", h("tr", h("th", "What"), h("th", "Before"), h("th", "After"))),
      h("tbody", rows.map((r) => r.set
        ? h("tr", h("td", r.name), h("td.before", r.removed.length ? `removed ${r.removed.join(", ")}` : ""), h("td", r.added.length ? `added ${r.added.join(", ")}` : ""))
        : h("tr", h("td", r.key !== undefined ? `${r.name} for ${r.key}` : r.name), h("td.before", r.before), h("td", r.after)))));
  }

  function renderSide() {
    if (!draw) return;
    const side = draw.side;
    clear(side);
    const an = st.an;
    const sel = st.selected;
    if (draw.mode === "focus") {
      side.append(h("div.sec", h("p.small", `Showing state #${an.num.get(st.focusId)} and its direct neighbours (${plural(draw.model.cards.size, "state")} of ${fmtInt(an.nodes.length)}).`),
        h("button.btn.sm", { onclick: () => { st.mode = "auto"; st.focusId = null; st.selected = null; renderDrawing(); } }, "← Back to the summary")));
    }
    if (sel && sel.kind === "edge") { side.append(edgeDetails(sel.e)); return; }
    if (sel && sel.kind === "node" && an.byId.has(sel.id)) { side.append(nodeDetails(sel.id)); return; }
    if (sel && sel.kind === "lane") { side.append(laneDetails(sel.laneKey)); return; }
    if (draw.model.kind === "summary") { side.append(bigIntro()); return; }
    side.append(h("div.sec",
      h("h3", "How to read this"),
      h("p", "Each card is one state the system can be in. Arrows are steps (actions) that move the system from one state to the next; the step name is on the arrow."),
      h("p", `Columns group the states by ${laneDescription(laneOpt())}. Change this with “Columns by”.`),
      h("p", "Click a card to see all its values and every step in and out; click an arrow to see exactly what that step changes."),
      an.varying.length ? null : h("p.small.muted", "No variable ever changes.")));
    if (st.search && draw.mode !== "focus") side.append(searchResults());
  }

  function nodeDetails(id) {
    const an = st.an;
    const n = an.byId.get(id);
    const par = an.parent.get(id);
    const changed = new Set(par ? an.vars.filter((v) => an.canonOf(id, v) !== an.canonOf(par, v)) : []);
    const badges = nodeBadges(id, activeRule());
    const outs = an.outs.get(id), ins = an.ins.get(id), loops = an.loops.get(id);
    const frag = h("div");
    frag.append(h("div.sec",
      h("h3", `State #${an.num.get(id)}`, badges.map((b) => h(`span.sg-pill.${b.cls}`, { title: b.tip || "" }, b.text)), h("span", { style: { flex: 1 } }),
        h("button.btn.sm", { title: "Step through the model from this state", onclick: () => app.exploreFrom(n.values, `graph state #${an.num.get(id)}`) }, "▶ Explore from here")),
      par ? h("p.small.muted", `First reached from #${an.num.get(par)} by ${an.parentEdge.get(id).label}; highlighted values changed in that step.`) : null,
      h("div.sg-vars", an.vars.map((v) => [h("span.k", v), h("span.v", { class: changed.has(v) ? "chg" : "" }, formatValue(n.values[v]))]))));
    frag.append(h("div.sec", h("h4", `What can happen next (${outs.length})`),
      outs.length ? h("div.sg-steps", outs.map((e) => stepButton(e, e.target, "out"))) : h("p.small", (finalBadge(id) || {}).tip || (loops.length ? "Only steps that change nothing." : "")),
      loops.length ? h("p.small.muted", `Also ${plural(loops.length, "step")} that change nothing: ${loops.map((e) => e.label).join(", ")}.`) : null));
    frag.append(h("div.sec", h("h4", `How you get here (${ins.length})`),
      ins.length ? h("div.sg-steps", ins.map((e) => stepButton(e, e.source, "in"))) : h("p.small.muted", n.initial ? "This is a start state." : "No step leads here in the explored part.")));
    frag.append(h("div.sec", h("details", h("summary.small.muted", "TLA+ text of this state (as printed by TLC)"), h("pre.small", n.label || ""))));
    return frag;
  }

  function edgeDetails(e) {
    const an = st.an;
    const frag = h("div");
    if (e.summary) {
      frag.append(h("div.sec", h("h3", e.label), h("p.small", `${plural(e.count, "step")} of kind ${e.action} go from “${draw.model.cards.get(e.source).title}” to “${draw.model.cards.get(e.target).title}”.`)));
      return frag;
    }
    const rows = diffStates(an.byId.get(e.source).values, an.byId.get(e.target).values, an.vars);
    const args = stepArgsText(e);
    frag.append(h("div.sec",
      h("h3", h("span.sw", { style: { background: an.color.get(e.action), width: "14px", height: "4px", borderRadius: "2px", display: "inline-block" } }), `Step: ${e.label}`),
      args ? h("p.small", "With ", h("code", args)) : null,
      h("div.sg-steps", h("button", { onclick: () => selectNode(e.source) }, h("span", "From"), h("span.to", `#${an.num.get(e.source)}`)),
        h("button", { onclick: () => selectNode(e.target) }, h("span", "To"), h("span.to", `#${an.num.get(e.target)}`)))));
    frag.append(h("div.sec", h("h4", "What this step changes here"), diffTable(rows)));
    frag.append(h("div.sec", h("h4", h("span", "What is "), stepNameButton(e.action), "?"), stepBody(e.action)));
    return frag;
  }

  function laneDetails(laneKey) {
    const an = st.an;
    const lane = draw.model.stateLanes.find((l) => l.key === laneKey);
    const frag = h("div");
    if (!lane) return frag;
    frag.append(h("div.sec", h("h3", lane.head), h("p.small.muted", `${plural(lane.ids.length, "state")}. Pick one to see it with its neighbours.`),
      h("div.sg-results", lane.ids.slice(0, 300).map((id) => h("button", { onclick: () => selectNode(id) }, `#${an.num.get(id)}  ${an.varying.map((v) => `${v}: ${formatValue(an.byId.get(id).values[v])}`).join("; ")}`))),
      lane.ids.length > 300 ? h("p.small.muted", `… and ${fmtInt(lane.ids.length - 300)} more; use “Find a state”.`) : null));
    return frag;
  }

  function searchResults() {
    const an = st.an;
    const ids = matchIds();
    return h("div.sec", h("h4", `Matching states (${fmtInt(ids.length)})`),
      ids.length ? h("div.sg-results", ids.slice(0, 100).map((id) => h("button", { onclick: () => selectNode(id) }, `#${an.num.get(id)}  ${an.varying.map((v) => `${v}: ${formatValue(an.byId.get(id).values[v])}`).join("; ")}`))) : h("p.small.muted", "No state matches."),
      ids.length > 100 ? h("p.small.muted", `Showing the first 100.`) : null);
  }

  function bigIntro() {
    const an = st.an;
    const N = an.nodes.length;
    const opt = laneOpt();
    const frag = h("div");
    frag.append(h("div.sec",
      h("h3", `${st.data.complete === false ? "At least " : ""}${plural(N, "state")}: too many to draw one by one`),
      h("p", `This summary groups the states by ${laneDescription(opt)}. Each arrow counts the steps between two groups.`),
      st.data.complete === false ? h("p.small", { style: { color: "var(--warn)" } }, "Only the explored states are counted; the model has more.") : null,
      h("p.small.muted", "Use “Find a state” above to look at single states with their neighbours, or click a group."),
      N <= MAX_FORCE ? h("button.btn.sm", { onclick: () => { st.mode = "all"; renderDrawing(); } }, `Draw all ${fmtInt(N)} states anyway`) : null));
    if (st.search) frag.append(searchResults());
    if (opt.kind !== "depth" && app.cfg) frag.append(lifecycleSection(opt));
    return frag;
  }

  function lifecycleExpr(opt) {
    if (opt.kind === "var") return opt.var;
    const k = JSON.parse(opt.keyCanon);
    if (k.t === "int" || k.t === "model") return `${opt.var}[${k.v}]`;
    if (k.t === "str") return `${opt.var}[${JSON.stringify(k.v)}]`;
    return null;
  }

  function lifecycleSection(opt) {
    const expr = lifecycleExpr(opt);
    const sec = h("div.sec", h("h4", "Over all reachable states"));
    if (!expr) return sec;
    const lc = st.lifecycle && st.lifecycle.expr === expr ? st.lifecycle : null;
    if (!lc) {
      sec.append(h("p.small.muted", `The summary above only counts the loaded states. TLC can follow ${expr} through every reachable state (up to 200,000).`),
        h("button.btn.sm", { onclick: () => runLifecycle(expr) }, `Follow ${expr} through all states`));
    } else if (lc.state === "running") sec.append(h("div.small", h("span.spinner"), ` Following ${expr} through every reachable state…`));
    else if (lc.state === "error") sec.append(h("div.error-box", lc.error || "Failed"));
    else if (lc.result) {
      const r = lc.result;
      if (r.complete === false) sec.append(h("p.small", { style: { color: "var(--warn)" } }, "Partial: the model was too big to explore completely."));
      sec.append(h("p.small.muted", `${plural(r.nodes.length, "distinct value")}${r.states_total != null ? ` across ${fmtInt(r.states_total)} states` : ""}.`));
      if (lc.mermaid) sec.append(createDiagram(lc.mermaid, { title: `lifecycle of ${expr}` }));
    }
    return sec;
  }

  function runLifecycle(expr) {
    st.lifecycle = { expr, state: "running" };
    renderSide();
    post("/api/lifecycle", { ...app.specParams(), expression: expr })
      .then(({ job }) => {
        const tick = async () => {
          try {
            const d = await get(`/api/jobs/${job}?since=999999999`);
            if (d.state === "running") { setTimeout(tick, 500); return; }
            st.lifecycle = { expr, state: d.state, result: d.result, mermaid: d.mermaid, error: d.error };
          } catch (e) { st.lifecycle = { expr, state: "error", error: e.message }; }
          renderSide();
        };
        tick();
      })
      .catch((e) => { st.lifecycle = { expr, state: "error", error: e.message }; renderSide(); });
  }

  // -- wiring -------------------------------------------------------------------------------
  app.on("spec", () => {
    const key = `${app.spec}|${app.cfg}`;
    if (key !== st.lastKey) { st.data = null; st.an = null; st.error = null; st.selected = null; st.rule = ""; st.rules = null; st.laneKey = null; }
    renderAll();
  });
  app.on("analysis", () => {
    if (st.data) { const sel = st.selected; st.an = analyseGraph(st.data, app.ir); st.selected = sel; }
    renderAll();
  });

  renderAll();
  return {
    onShow() { if (draw && draw.fit && !draw.fitted) requestAnimationFrame(() => draw && draw.fit(true)); },
    onKey(ev) { if (ev.key === "Escape" && st.selected) { st.selected = null; renderSide(); applyHighlight(); } },
    load,
  };
}
