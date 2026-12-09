// "The design at a glance": an interactive whiteboard drawn from the DesignModel
// (tlaviz/review_types.py) - actor boxes holding their state chips, channel pipes and
// step arrows - plus an animated replay of real runs driven by TraceEvents.
import { h, clear, append } from "./util.js";
import { post } from "./api.js";
import { formatValue } from "./values.js";
import { renderProse, refChip, openPopover } from "./prose.js";
import { stepLink } from "./step-popover.js";

const NS = "http://www.w3.org/2000/svg";
const svgEl = (tag, attrs = {}) => {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  return e;
};
const reducedMotion = () => window.matchMedia && window.matchMedia("(prefers-reduced-motion: reduce)").matches;
const cut = (s, n) => (s.length > n ? s.slice(0, n - 1) + "…" : s);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

function joinWords(list) {
  if (list.length <= 1) return list.join("");
  return `${list.slice(0, -1).join(", ")} and ${list[list.length - 1]}`;
}

/** Compact one-line value for a chip: functions keyed by actor members as "c1=1 c2=0". */
export function compactValue(v, max = 30) {
  if (!v || typeof v !== "object") return String(v);
  if (v.t === "fn" && v.v.length && v.v.length <= 6) {
    return cut(v.v.map(([k, x]) => `${formatValue(k)}=${formatValue(x)}`).join(" "), max);
  }
  if (v.t === "set") return v.v.length ? cut(formatValue(v), max) : "∅";
  return cut(formatValue(v), max);
}

/** Channels a step receives from (per its design role) without taking a message in this event:
 *  read-only receives, e.g. a client reading a reply that stays in the channel. */
export function readOnlyReceives(design, ev) {
  if (!design || !ev || !ev.action) return [];
  const role = design.actions.find((r) => r.action === ev.action || r.action === String(ev.action).replace(/\(.*$/, ""));
  const taken = new Set((ev.taken || []).map(([ch]) => ch));
  return ((role && role.receives) || []).filter((ch) => !taken.has(ch));
}

/** Plain-English sentence for one TraceEvent. */
export function describeEvent(ev, design) {
  if (!ev) return "";
  if (ev.index === 0 || !ev.action) return "The system starts.";
  const who = ev.actor_instance ? `${ev.actor_instance} does ` : "";
  const parts = [`${who}${ev.action}`];
  for (const [ch, msg] of ev.sent || []) parts.push(`sends ${cut(formatValue(msg), 60)} on ${ch}`);
  const role = design ? design.actions.find((r) => r.action === String(ev.action).replace(/\(.*$/, "")) : null;
  for (const [ch, msg] of ev.taken || []) parts.push(role && (role.receives || []).includes(ch) ? `receives ${cut(formatValue(msg), 60)} from ${ch} (and removes it)` : `removes ${cut(formatValue(msg), 60)} from ${ch}`);
  for (const ch of readOnlyReceives(design, ev)) parts.push(`reads a message from ${ch}`);
  const ch = (ev.changes || []).map((c) => `${c.variable}${c.key ? `[${c.key}]` : ""} → ${cut(formatValue(c.after), 30)}`);
  if (ch.length) parts.push(`changes ${ch.slice(0, 4).join(", ")}${ch.length > 4 ? ", …" : ""}`);
  if (parts.length === 1) parts.push("(nothing changes)");
  return parts.join("; ") + ".";
}

const singular = (ch) => (/ies$/.test(ch) ? ch.replace(/ies$/, "y") : /[^s]s$/.test(ch) ? ch.slice(0, -1) : null);

/** Plain verb for a step's connection to a channel / the shared state (shown on the arrow). */
export function arrowVerb(dir, channel, role, chan) {
  if (dir === "send") { const one = singular(channel); return one ? `sends ${one}` : `sends to ${channel}`; }
  if (dir === "recv") return (chan && (chan.removers || []).includes(role.action)) || (role.removes || []).includes(channel) ? "receives (removes it)" : "reads (leaves it there)";
  if (dir === "remove") return "removes";
  if (dir === "update") return "updates";
  return "reads";
}

/** Message loss: an environment step that only removes messages (no sends, no state writes). */
export function isLossStep(r) {
  return !r.actor && r.kind === "environment" && !(r.sends || []).length && !(r.writes || []).length && (r.removes || []).length > 0;
}

const READS_KEY = "tlaviz.design.reads";
const CHIP_LIMIT = 6; // state chips shown per box before "+N more"
const STEP_LIMIT = 6; // step chips shown per box before grouping / "+N more"
const SHARED_LIMIT = 12; // the shared state box is wide: show a little more
const AGG_MIN = 4; // this many steps with the same box, target and kind share one arrow
const FOCUS_MAX = 10; // in focus mode, expand an aggregated arrow into single-step arrows up to this many

/** Steps of one box grouped by the channels they use (deterministic): [{label, steps}] in first-appearance order. */
export function groupSteps(steps, channelNames) {
  const groups = new Map();
  for (const r of steps) {
    const chans = [...new Set([...(r.sends || []), ...(r.receives || []), ...(r.removes || [])].filter((c) => channelNames.has(c)))].sort();
    const key = chans.join("/");
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(r);
  }
  const out = [...groups.entries()].filter(([k]) => k).map(([k, list]) => ({ label: `steps on ${k}`, steps: list }));
  if (groups.has("")) out.push({ label: out.length ? "other steps" : "steps", steps: groups.get("") });
  return out;
}

/** Variables checked by an always-true rule in some setup of the model other than `cfg` (from /api/guarantees). */
export function checkedElsewhere(G, cfg) {
  const vars = new Set();
  const bySetup = new Map();
  const unlisted = [];
  for (const g of (G && G.guarantees) || []) {
    if (g.kind !== "invariant" && g.kind !== "type") continue;
    const row = (G.matrix || {})[g.name] || {};
    if (Object.values(row).every((s) => s === "not_listed")) unlisted.push(g.name);
    const setups = Object.keys(row).filter((c) => c !== cfg && row[c] !== "not_listed");
    if (!setups.length) continue;
    for (const v of g.reads || []) vars.add(v);
    for (const c of setups) { if (!bySetup.has(c)) bySetup.set(c, []); bySetup.get(c).push(g.name); }
  }
  return { vars, bySetup, unlisted };
}

/**
 * opts: {design, ctx}
 * returns {el, select, clearSelection, highlightVars, showStep, clearReplay, redraw, canvas, design}
 *
 * Layout (deterministic, see computeFlowLayout): participants (actors and every step not tied to
 * one participant) are columns left→right in message order; channels sit between their sender
 * and receiver columns (forward ones above, replies below); the shared state box is at the bottom.
 * Every arrow is labelled "<Step>: <verb>" from the DesignModel roles.
 */
export function createWhiteboard({ design, ctx }) {
  const pieces = new Map(design.state.map((p) => [p.variable, p]));
  const channels = new Map(design.channels.map((c) => [c.variable, c]));
  const roles = new Map(design.actions.map((a) => [a.action, a]));
  const actorNames = new Set(design.actors.map((a) => a.name));
  const solo = !design.actors.length;
  const loss = design.actions.filter(isLossStep);
  const lossByChan = new Map();
  for (const r of loss) for (const c of r.removes) { if (!lossByChan.has(c)) lossByChan.set(c, []); lossByChan.get(c).push(r.action); }
  const boxSteps = design.actions.filter((r) => !(r.actor && actorNames.has(r.actor)) && !isLossStep(r));
  // Steps not tied to a participant that use no channel: one shared box when there are many.
  const writeOnly = boxSteps.filter((r) => ![...(r.sends || []), ...(r.receives || []), ...(r.removes || [])].some((c) => channels.has(c)));
  const envGrouped = new Set(writeOnly.length > (solo ? 6 : 3) ? writeOnly.map((r) => r.action) : []);
  const boxKeyOf = (r) => (r.actor && actorNames.has(r.actor) ? r.actor : envGrouped.has(r.action) ? "envgroup" : `step:${r.action}`);
  const sharedVars = new Set(design.state.filter((p) => !p.is_channel && !channels.has(p.variable) && !(p.owner && actorNames.has(p.owner))).map((p) => p.variable));
  let showReads = localStorage.getItem(READS_KEY) === "1";
  const channelNames = new Set(channels.keys());
  // Coverage of the CURRENT setup: if it checks no always-true rule, chips are neutral (see coverage below).
  const app = window.tlaviz || null;
  let model = null; // the analysed model config of the current setup (app.ir.model), once known
  const cov = { none: false, elsewhere: null, bySetup: null, labels: {} };

  const chipEls = new Map(); // variable -> chip
  const stepEls = new Map(); // action -> [elements] (pills, step boxes, loss annotations)
  const chanEls = new Map(); // channel -> pill button
  const actorEls = new Map(); // actor -> box
  const nodeOf = new Map(); // column key | "chan:x" | "shared" -> positioned element
  const addStepEl = (a, e) => { if (!stepEls.has(a)) stepEls.set(a, []); stepEls.get(a).push(e); };

  const canvas = h("div.dz-canvas");
  const arrowSvg = svgEl("svg", { class: "dz-arrows", "aria-hidden": "true" });
  const defs = svgEl("defs");
  for (const k of ["msg", "state"]) {
    const m = svgEl("marker", { id: `dz-head-${k}`, viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto-start-reverse" });
    m.append(svgEl("path", { d: "M0,0 L10,5 L0,10 z", class: `dz-head ${k}` }));
    defs.append(m);
  }
  arrowSvg.append(defs);
  const labelLayer = h("div.dz-labels");
  canvas.append(arrowSvg);
  const side = h("aside.wb-side", { "aria-live": "polite" });

  // -- nodes -------------------------------------------------------------------------------
  function paintChip(el, p) {
    let state, badge, title;
    if (!cov.none) {
      const covered = (p.checked_by || []).length > 0;
      state = covered ? "covered" : "uncovered";
      badge = covered ? "✓" : "⚠";
      title = covered ? `checked by ${p.checked_by.join(", ")}` : "no rule checks it - a wrong value here would go unnoticed";
    } else if (cov.elsewhere && !cov.elsewhere.has(p.variable)) {
      state = "uncovered"; badge = "⚠"; title = "no setup of this model checks it";
    } else {
      state = "neutral"; badge = ""; title = cov.elsewhere ? "not checked in this setup; checked in another setup" : "this setup checks no always-true rules";
    }
    el.classList.remove("covered", "uncovered", "neutral");
    el.classList.add(state);
    const b = el.querySelector(".dz-badge");
    b.textContent = badge;
    b.hidden = !badge;
    b.setAttribute("aria-label", title);
    el.title = `${p.variable}: ${title}`;
  }
  function chip(p) {
    const el = h("button.dz-chip", { type: "button", onclick: () => select("var", p.variable) },
      h("span.dz-chip-row", h("span.dz-badge"), h("span.dz-chip-name", p.variable)), h("span.dz-chip-val"));
    paintChip(el, p);
    chipEls.set(p.variable, el);
    return el;
  }
  // "+N more" lists that expand in place (and stay expanded across redraws)
  const expandedLists = new Set();
  function collapsible(key, items, limit, cls = "dz-chips") {
    const box = h(`div.${cls}`);
    if (items.length <= limit + 1) { box.append(...items); return box; }
    const extra = items.slice(limit);
    const more = h("button.dz-more", { type: "button", "aria-expanded": "false" });
    const sync = () => {
      const open = expandedLists.has(key);
      for (const e of extra) e.hidden = !open;
      more.textContent = open ? "show less" : `+${extra.length} more`;
      more.setAttribute("aria-expanded", String(open));
    };
    more.addEventListener("click", (ev) => { ev.stopPropagation(); if (expandedLists.has(key)) expandedLists.delete(key); else expandedLists.add(key); sync(); relayout(); });
    box.append(...items, more);
    box._open = () => { if (!expandedLists.has(key)) { expandedLists.add(key); sync(); } };
    sync();
    return box;
  }
  const listOf = new Map(); // step / variable -> collapsible list that contains it
  const sec = (key, label, kids, limit = CHIP_LIMIT, names = []) => {
    if (!kids.length) return null;
    const list = collapsible(key, kids, limit);
    names.forEach((n) => listOf.set(n, list));
    return h("div.dz-sec", h("div.dz-sec-label", label), list);
  };
  /** Steps of a box: flat when few, else grouped by the channels they use (each group collapsible). */
  function stepSection(boxKey, steps, label = "can do") {
    if (!steps.length) return null;
    if (steps.length <= STEP_LIMIT + 1) return sec(`${boxKey}|steps`, label, steps.map(stepPill), STEP_LIMIT, steps.map((r) => r.action));
    const groups = groupSteps(steps, channelNames);
    if (groups.length < 2) return sec(`${boxKey}|steps`, `${label} (${steps.length})`, steps.map(stepPill), STEP_LIMIT, steps.map((r) => r.action));
    return h("div.dz-sec", h("div.dz-sec-label", `${label} (${steps.length})`),
      groups.map((g) => {
        const list = collapsible(`${boxKey}|${g.label}`, g.steps.map(stepPill), 3);
        g.steps.forEach((r) => listOf.set(r.action, list));
        return h("div.dz-group", h("div.dz-group-label", `${g.label} (${g.steps.length})`), list);
      }));
  }

  function stepPill(r) {
    const el = h("button.dz-step", { type: "button", onclick: () => select("step", r.action), title: `Step ${r.action}: click to see its connections` }, r.action);
    addStepEl(r.action, el);
    return el;
  }

  for (const a of design.actors) {
    const owned = design.state.filter((p) => p.owner === a.name && !p.is_channel && !channels.has(p.variable));
    const steps = design.actions.filter((r) => r.actor === a.name);
    const box = h("div.dz-node.dz-box.dz-actor", { "data-key": a.name },
      h("div.dz-head", h("button.dz-title", { type: "button", onclick: () => select("actor", a.name) }, a.name),
        a.members.length ? h("span.dz-sub", `${a.members.length === 1 ? "1 member" : `${a.members.length} members`}: ${cut(a.members.join(", "), 40)}`) : null),
      sec(`${a.name}|state`, `remembers (one copy each${owned.length > CHIP_LIMIT + 1 ? `, ${owned.length}` : ""})`, owned.map(chip), CHIP_LIMIT, owned.map((p) => p.variable)),
      stepSection(a.name, steps));
    actorEls.set(a.name, box);
    nodeOf.set(a.name, box);
  }
  for (const r of boxSteps) {
    if (envGrouped.has(r.action)) continue;
    const box = h("div.dz-node.dz-box.dz-stepbox", { "data-key": `step:${r.action}` },
      h("div.dz-head", h("button.dz-title.dz-step-title", { type: "button", onclick: () => select("step", r.action), title: "Click to see its connections" }, r.action)),
      solo ? null : h("div.dz-sub", "step not tied to one participant"),
      h("div.dz-explain", stepLink(r.action, { label: "what does it do?" })));
    addStepEl(r.action, box);
    nodeOf.set(`step:${r.action}`, box);
  }
  if (envGrouped.size) {
    const steps = writeOnly;
    const box = h("div.dz-node.dz-box.dz-stepbox.dz-envgroup", { "data-key": "envgroup" },
      h("div.dz-head", h("span.dz-title.plain", solo ? "Steps" : "Steps not tied to one participant")),
      stepSection("envgroup", steps, solo ? "the system can" : "steps"));
    nodeOf.set("envgroup", box);
  }
  for (const c of design.channels) {
    const pill = h("button.dz-chan", { type: "button", onclick: () => select("channel", c.variable), title: `Message channel ${c.variable}: click to see who uses it` },
      h("span.dz-chan-name", c.variable),
      c.fields && c.fields.length ? h("span.dz-chan-fields", `{ ${cut(c.fields.join(", "), 40)} }`) : null,
      h("span.dz-chan-val"));
    chanEls.set(c.variable, pill);
    const lost = lossByChan.get(c.variable) || [];
    const note = lost.length ? h("div.dz-loss", "✕ can be lost (", lost.map((a, i) => [i ? ", " : "", stepLink(a)]), ")") : null;
    if (note) for (const a of lost) addStepEl(a, note);
    const wrap = h("div.dz-node.dz-chan-wrap", { "data-key": `chan:${c.variable}` }, pill, note);
    nodeOf.set(`chan:${c.variable}`, wrap);
  }
  const sharedChips = [...sharedVars].map((v) => chip(pieces.get(v)));
  // pieces owned by something that is not a participant (defensive) also go to the shared box
  const sharedWriters = design.actions.filter((r) => !isLossStep(r) && (r.writes || []).some((v) => sharedVars.has(v)));
  const writersBtn = sharedWriters.length
    ? h("button.dz-more", { type: "button", title: "Which steps change the shared state",
      onclick: (ev) => listPopover(ev.currentTarget, `Steps that update ${solo ? "the state" : "the shared state"}`, sharedWriters.map((r) => r.action), (a) => (roles.get(a).writes || []).filter((v) => sharedVars.has(v)).join(", ")) },
    `updated by ${sharedWriters.length} step${sharedWriters.length === 1 ? "" : "s"}`)
    : null;
  const sharedBox = sharedChips.length
    ? h("div.dz-node.dz-box.dz-shared", { "data-key": "shared" },
      h("div.dz-head", h("span.dz-title.plain", solo ? "State of the system" : "Shared state"), h("span.dz-sub", solo ? "" : "not owned by one participant"), writersBtn),
      (() => { const l = collapsible("shared|state", sharedChips, SHARED_LIMIT); [...sharedVars].forEach((v) => listOf.set(v, l)); return l; })())
    : null;
  if (sharedBox) nodeOf.set("shared", sharedBox);
  for (const n of nodeOf.values()) canvas.append(n);
  canvas.append(labelLayer);

  /** Popover listing steps (each explains itself), with an optional detail per step. */
  function listPopover(anchor, title, actions, detail) {
    openPopover(anchor, title, () => h("ul.dz-steplist", actions.map((a) => h("li", stepLink(a), detail ? h("span.muted.small", ` ${detail(a)}`) : null,
      h("button.btn.sm.ghost", { type: "button", title: "Show only this step's connections", onclick: () => { document.querySelector(".popover .btn[aria-label=Close]")?.click(); focusStep(a); } }, "focus")))));
  }

  // -- legend ------------------------------------------------------------------------------
  const anyReads = design.actions.some((r) => !isLossStep(r) && (r.reads || []).some((v) => sharedVars.has(v) && !(r.writes || []).includes(v)));
  const readsToggle = anyReads ? h("label.dz-toggle", h("input", { type: "checkbox", checked: showReads, onchange: (ev) => { showReads = ev.target.checked; localStorage.setItem(READS_KEY, showReads ? "1" : "0"); relayout(); } }), " show which steps read the shared state") : null;
  const resetBtn = h("button.btn.sm.dz-reset", { type: "button", hidden: true, onclick: () => clearSelection() }, "Show everything");
  const covLegend = h("span.dz-cov-legend");
  const banner = h("div.dz-banner", { hidden: true, role: "note" });
  const legend = h("div.dz-legend",
    covLegend,
    design.channels.length ? h("span", h("span.dz-line.send"), " sends") : null,
    design.channels.length ? h("span", h("span.dz-line.recv"), " receives / reads") : null,
    sharedBox ? h("span", h("span.dz-line.update"), " updates state") : null,
    loss.length ? h("span", h("span.dz-x", "✕"), " can be lost") : null,
    readsToggle,
    h("span.muted", "Click anything to focus on its connections; click a step name to see what it does."),
    resetBtn);
  function renderCoverage() {
    clear(covLegend);
    if (!cov.none) covLegend.append(h("span", h("span.dz-badge.ok", "✓"), " checked by a rule"), " ", h("span", h("span.dz-badge.warn", "⚠"), " nothing checks it"));
    else if (cov.elsewhere) covLegend.append(h("span", h("span.dz-badge.warn", "⚠"), " no setup of this model checks it"));
    banner.hidden = !cov.none;
    clear(banner);
    if (!cov.none) return;
    const props = (model && model.properties) || [];
    banner.append(h("strong", "This setup checks no always-true rules, so no state is checked here."),
      props.length ? ` (It checks ${props.join(", ")}, a rule about whole runs.)` : "");
    if (cov.bySetup && cov.bySetup.size) {
      banner.append(" Checked in other setups of this model: ",
        [...cov.bySetup.entries()].map(([c, rules], i) => [i ? "; " : "", h("strong", cov.labels[c] || c.replace(/^.*\//, "")), ` (${rules.length} rule${rules.length === 1 ? "" : "s"}: ${rules.slice(0, 3).join(", ")}${rules.length > 3 ? ", …" : ""})`]), ".");
    } else if (cov.bySetup) banner.append(" No other setup of this model checks one either.");
    if (cov.unlisted && cov.unlisted.length) banner.append(` The spec defines ${cov.unlisted.length} always-true rule${cov.unlisted.length === 1 ? "" : "s"} that no setup lists (${cov.unlisted.slice(0, 3).join(", ")}${cov.unlisted.length > 3 ? ", …" : ""}).`);
    if (cov.elsewhere) banner.append(" ⚠ marks state that no setup checks.");
  }
  /** (Re)read the current setup's rules from the analysis; the analysis may arrive after the design. */
  function refreshCoverage() {
    const m = app && app.ir && app.ir.model ? app.ir.model : null;
    if (!m || m === model) return;
    model = m;
    cov.none = !(m.invariants || []).length;
    cov.elsewhere = null; cov.bySetup = null;
    for (const [v, c] of chipEls) paintChip(c, pieces.get(v));
    renderCoverage();
    if (cov.none && app.spec) {
      const mine = m;
      post("/api/guarantees", app.specParams()).then((G) => {
        if (model !== mine) return;
        const r = checkedElsewhere(G, app.cfg);
        cov.elsewhere = r.vars; cov.bySetup = r.bySetup; cov.unlisted = r.unlisted; cov.labels = G.model_labels || {};
        for (const [v, c] of chipEls) paintChip(c, pieces.get(v));
        renderCoverage();
        relayout();
      }).catch(() => { /* banner + neutral chips stay */ });
    }
  }
  renderCoverage();
  refreshCoverage();
  if (app && app.on) app.on("analysis", () => { refreshCoverage(); relayout(); });

  const scroll = h("div.dz-scroll", canvas);
  const el = h("div.wb.dz", legend, banner, h("div.wb-main", scroll, side));

  // -- connections (one per step × channel/shared box, each labelled) ---------------------
  /** One arrow per (box, target, kind); groups of AGG_MIN+ steps are one "verb · N steps" arrow,
   *  except the ones the current focus expands into single-step arrows. */
  function connections() {
    const single = rawConnections();
    const groups = new Map();
    for (const c of single) {
      const k = `${c.box}|${c.target}|${c.dir}`;
      if (!groups.has(k)) groups.set(k, []);
      groups.get(k).push(c);
    }
    const out = [];
    for (const list of groups.values()) {
      let expand = list.length < AGG_MIN;
      let keep = list;
      if (!expand && sel) {
        if ((sel.kind === "actor" && list[0].box === sel.name) || (sel.kind === "channel" && list[0].channel === sel.name)) expand = list.length <= FOCUS_MAX;
        else if (sel.kind === "step" && list.some((c) => c.action === sel.name)) {
          out.push(...list.filter((c) => c.action === sel.name).map((c) => ({ ...c, actions: [c.action] })));
          keep = list.filter((c) => c.action !== sel.name);
          if (keep.length < AGG_MIN) { out.push(...keep.map((c) => ({ ...c, actions: [c.action] }))); continue; }
        }
      }
      if (expand) { out.push(...keep.map((c) => ({ ...c, actions: [c.action] }))); continue; }
      const c0 = keep[0];
      const verb = { send: "sends", recv: "receives / reads", remove: "removes", update: "updates", read: "reads" }[c0.dir];
      out.push({ ...c0, action: null, actions: keep.map((c) => c.action), agg: true, other: keep.length !== list.length,
        verb, vars: [...new Set(keep.flatMap((c) => c.vars || []))] });
    }
    return out;
  }

  function rawConnections() {
    const out = [];
    const boxKey = boxKeyOf;
    for (const r of design.actions) {
      if (isLossStep(r)) continue;
      const from = boxKey(r);
      if (!nodeOf.has(from)) continue;
      for (const c of r.sends || []) if (chanEls.has(c)) out.push({ action: r.action, box: from, target: `chan:${c}`, channel: c, dir: "send" });
      for (const c of r.receives || []) if (chanEls.has(c)) out.push({ action: r.action, box: from, target: `chan:${c}`, channel: c, dir: "recv" });
      for (const c of r.removes || []) if (chanEls.has(c) && !(r.receives || []).includes(c)) out.push({ action: r.action, box: from, target: `chan:${c}`, channel: c, dir: "remove" });
      if (sharedBox && (r.writes || []).some((v) => sharedVars.has(v))) out.push({ action: r.action, box: from, target: "shared", vars: (r.writes || []).filter((v) => sharedVars.has(v)), dir: "update" });
      if (sharedBox && showReads) {
        const rd = (r.reads || []).filter((v) => sharedVars.has(v) && !(r.writes || []).includes(v));
        if (rd.length) out.push({ action: r.action, box: from, target: "shared", vars: rd, dir: "read" });
      }
    }
    for (const c of out) c.verb = arrowVerb(c.dir, c.channel, roles.get(c.action), c.channel ? channels.get(c.channel) : null);
    return out;
  }

  // -- layout ------------------------------------------------------------------------------
  const flow = computeFlowLayout(design, boxKeyOf);
  let arrows = []; // {path, label, action, channel, vars, dir}
  let rects = new Map(); // node key -> {x,y,w,h}

  function relayout() {
    if (!canvas.isConnected || !scroll.clientWidth) return;
    if (!model) refreshCoverage();
    const size = new Map();
    for (const [k, n] of nodeOf) size.set(k, { w: n.offsetWidth, h: n.offsetHeight });
    const PAD = 28, MIN_GAP = 170, TRACK_GAP = 70, LANE_GAP = 74;
    const order = flow.order.filter((k) => nodeOf.has(k));
    const rank = new Map(order.map((k, i) => [k, i]));
    // gaps between columns: room for the channels that sit exactly in that gap + their labels
    const gaps = order.slice(1).map(() => (design.channels.length ? MIN_GAP : 40));
    const lanes = { top: [], bottom: [] };
    const chanPl = new Map();
    for (const c of design.channels) {
      const pl = flow.channels.get(c.variable) || { lane: "loose" };
      chanPl.set(c.variable, pl);
      if (pl.lane === "top" || pl.lane === "bottom") {
        const lo = Math.min(pl.from, pl.to), hi = Math.max(pl.from, pl.to);
        const w = size.get(`chan:${c.variable}`).w + 120;
        const per = w / (hi - lo);
        for (let i = lo; i < hi; i++) gaps[i] = Math.max(gaps[i], per);
        // tracks: channels of a lane whose spans overlap get separate rows
        let t = lanes[pl.lane].findIndex((used) => used.every(([a, b]) => hi <= a || lo >= b));
        if (t < 0) { t = lanes[pl.lane].length; lanes[pl.lane].push([]); }
        lanes[pl.lane][t].push([lo, hi]);
        pl.track = t;
      }
    }
    const colX = [];
    let x = PAD;
    order.forEach((k, i) => { colX.push(x); x += size.get(k).w + (i < gaps.length ? gaps[i] : 0); });
    let flowW = x + PAD;
    const trackH = (lane, t) => Math.max(40, ...design.channels.filter((c) => chanPl.get(c.variable).lane === lane && chanPl.get(c.variable).track === t).map((c) => size.get(`chan:${c.variable}`).h));
    let y = PAD;
    const trackY = { top: [], bottom: [] };
    for (let t = lanes.top.length - 1; t >= 0; t--) { trackY.top[t] = y; y += trackH("top", t) + TRACK_GAP; }
    const actorY = y;
    const rowH = Math.max(0, ...order.map((k) => size.get(k).h));
    y = actorY + rowH + (lanes.bottom.length ? LANE_GAP : 0);
    for (let t = 0; t < lanes.bottom.length; t++) { trackY.bottom[t] = y; y += trackH("bottom", t) + TRACK_GAP; }
    if (!lanes.bottom.length) y += 0;
    // channels below one column (same-column or one-sided) and loose ones
    const under = design.channels.filter((c) => chanPl.get(c.variable).lane === "under");
    const loose = design.channels.filter((c) => chanPl.get(c.variable).lane === "loose");
    const pos = new Map();
    const underY = y + (lanes.bottom.length ? 0 : LANE_GAP - 10);
    let underBottom = underY;
    const underByCol = new Map();
    for (const c of under) { const at = chanPl.get(c.variable).at; if (!underByCol.has(at)) underByCol.set(at, []); underByCol.get(at).push(c); }
    for (const [at, list] of underByCol) {
      let uy = underY;
      for (const c of list) {
        const s = size.get(`chan:${c.variable}`);
        const k = order[at];
        pos.set(`chan:${c.variable}`, { x: colX[at] + size.get(k).w / 2 - s.w / 2, y: uy, ...s });
        uy += s.h + TRACK_GAP;
      }
      underBottom = Math.max(underBottom, uy);
    }
    y = under.length ? underBottom : y;
    if (loose.length) {
      let lx = PAD;
      const ly = y + 10;
      let lh = 0;
      for (const c of loose) { const s = size.get(`chan:${c.variable}`); pos.set(`chan:${c.variable}`, { x: lx, y: ly, ...s }); lx += s.w + 40; lh = Math.max(lh, s.h); }
      flowW = Math.max(flowW, lx + PAD);
      y = ly + lh + TRACK_GAP;
    }
    let sharedPos = null;
    if (sharedBox) {
      // as wide as the flow above it, so most "updates" arrows can drop straight down into it
      sharedBox.style.width = `${Math.max(260, flowW - 2 * PAD)}px`;
      size.set("shared", { w: sharedBox.offsetWidth, h: sharedBox.offsetHeight });
      const s = size.get("shared");
      const sy = y + (y === actorY + rowH ? LANE_GAP + 20 : 30);
      sharedPos = { y: sy, ...s };
      y = sy + s.h + PAD;
    }
    const W = Math.max(flowW, sharedPos ? sharedPos.w + 2 * PAD : 0);
    const shift = (W - flowW) / 2;
    order.forEach((k, i) => pos.set(k, { x: colX[i] + shift, y: actorY, ...size.get(k) }));
    for (const c of design.channels) {
      const pl = chanPl.get(c.variable);
      const key = `chan:${c.variable}`;
      const s = size.get(key);
      if (pl.lane === "top" || pl.lane === "bottom") {
        const lo = Math.min(pl.from, pl.to), hi = Math.max(pl.from, pl.to);
        const left = colX[lo] + size.get(order[lo]).w, right = colX[hi];
        pos.set(key, { x: shift + (left + right) / 2 - s.w / 2, y: (pl.lane === "top" ? trackY.top : trackY.bottom)[pl.track], ...s });
      } else if (pos.has(key)) pos.get(key).x += shift;
    }
    if (sharedPos) pos.set("shared", { x: W / 2 - sharedPos.w / 2, ...sharedPos });
    // nothing may stick out on the left (e.g. a channel wider than the column it sits under)
    const minX = Math.min(...[...pos.values()].map((p) => p.x));
    const dx = minX < PAD ? PAD - minX : 0;
    if (dx) for (const p of pos.values()) p.x += dx;
    const maxX = Math.max(W, ...[...pos.values()].map((p) => p.x + p.w + PAD));
    for (const [k, n] of nodeOf) { const p = pos.get(k); if (!p) continue; n.style.left = `${p.x}px`; n.style.top = `${p.y}px`; }
    canvas.style.width = `${maxX}px`;
    canvas.style.height = `${y}px`;
    rects = pos;
    drawArrows();
  }

  // -- arrows ------------------------------------------------------------------------------
  const R = (k) => rects.get(k);
  const inside = (pt, r, m = 2) => pt.x > r.x + m && pt.x < r.x + r.w - m && pt.y > r.y + m && pt.y < r.y + r.h - m;

  function drawArrows() {
    for (const a of arrows) { a.path.remove(); a.label.remove(); }
    arrows = [];
    const W = parseFloat(canvas.style.width) || 0, H = parseFloat(canvas.style.height) || 0;
    arrowSvg.setAttribute("width", W);
    arrowSvg.setAttribute("height", H);
    const conns = connections();
    // which side of the box each connection leaves from
    for (const c of conns) {
      const b = R(c.box), t = R(c.target);
      if (!b || !t) continue;
      const tcx = t.x + t.w / 2, tcy = t.y + t.h / 2;
      c.side = t.y + t.h <= b.y + 4 ? "top" : t.y >= b.y + b.h - 4 ? "bottom" : tcx > b.x + b.w ? "right" : "left";
      c.tx = tcx; c.ty = tcy;
    }
    // spread anchors along each side, ordered by target position (fewer crossings)
    const groups = new Map();
    for (const c of conns) { if (!c.side) continue; const k = `${c.box}|${c.side}`; if (!groups.has(k)) groups.set(k, []); groups.get(k).push(c); }
    for (const [k, list] of groups) {
      const b = R(list[0].box);
      const horiz = list[0].side === "top" || list[0].side === "bottom";
      list.sort((p, q) => (horiz ? p.tx - q.tx : p.ty - q.ty) || String(p.action || p.actions.join()).localeCompare(String(q.action || q.actions.join())));
      list.forEach((c, i) => {
        const f = (i + 1) / (list.length + 1);
        if (horiz) { c.ax = b.x + 16 + f * (b.w - 32); c.ay = c.side === "top" ? b.y : b.y + b.h; c.adx = 0; c.ady = c.side === "top" ? -1 : 1; }
        else { c.ay = b.y + 16 + f * (b.h - 32); c.ax = c.side === "right" ? b.x + b.w : b.x; c.adx = c.side === "right" ? 1 : -1; c.ady = 0; }
      });
    }
    // target points: channel ends (left/right) when the channel is beside the anchor, else its near edge
    const ends = new Map();
    for (const c of conns) {
      if (c.ax === undefined) continue;
      const t = R(c.target);
      if (c.target === "shared") { c.end = "top"; }
      else if (t.x >= c.ax + 8) c.end = "left";
      else if (t.x + t.w <= c.ax - 8) c.end = "right";
      else c.end = t.y + t.h / 2 < c.ay ? "bottom" : "top";
      const k = `${c.target}|${c.end}`;
      if (!ends.has(k)) ends.set(k, []);
      ends.get(k).push(c);
    }
    for (const [, list] of ends) {
      const t = R(list[0].target);
      const end = list[0].end;
      if (end === "left" || end === "right") {
        list.sort((p, q) => p.ay - q.ay || p.ax - q.ax);
        const ch = nodeOf.get(list[0].target).querySelector(".dz-chan");
        const pillH = ch ? ch.offsetHeight : t.h;
        list.forEach((c, i) => {
          c.ex = end === "left" ? t.x : t.x + t.w;
          c.ey = t.y + pillH / 2 + (i - (list.length - 1) / 2) * Math.min(6, (pillH - 8) / Math.max(1, list.length));
          c.edx = end === "left" ? -1 : 1; c.edy = 0;
        });
      } else {
        // straight down where possible (target x = anchor x clamped to the box), at least 14px apart
        list.sort((p, q) => p.ax - q.ax);
        let prev = -Infinity;
        list.forEach((c) => {
          c.ex = Math.max(Math.min(c.ax, t.x + t.w - 14), t.x + 14, prev + 14);
          prev = c.ex;
          c.ey = end === "top" ? t.y : t.y + t.h;
          c.edx = 0; c.edy = end === "top" ? -1 : 1;
        });
        const over = prev - (t.x + t.w - 8);
        if (over > 0) list.forEach((c, i) => { c.ex = t.x + 14 + ((i + 1) / (list.length + 1)) * (t.w - 28); });
      }
    }
    const obstacles = [...rects.entries()];
    const crossings = (d, c) => {
      const p = svgEl("path", { d });
      arrowSvg.append(p);
      const len = p.getTotalLength();
      let n = 0;
      for (let s = 0.06; s <= 0.94; s += 0.04) {
        const pt = p.getPointAtLength(s * len);
        for (const [k, r] of obstacles) if (k !== c.box && k !== c.target && inside(pt, r)) n++;
      }
      p.remove();
      return n;
    };
    const placed = [];
    // State arrows into the shared box (below everything): down from the box, along a private
    // corridor just above the shared box, then down into it - never through another box.
    const stateConns = conns.filter((c) => c.target === "shared" && c.side === "bottom" && c.ex !== undefined)
      .sort((p, q) => Math.abs(p.ax - p.ex) - Math.abs(q.ax - q.ex) || p.ax - q.ax);
    stateConns.forEach((c, i) => { c.corridor = R("shared").y - 16 - 9 * i; });
    const ortho = (c, out) => {
      const r = 7;
      const { ax, ay, ex, ey, corridor: cy } = c;
      const sx = Math.sign(ex - ax);
      const pts = Math.abs(ex - ax) < 2 * r
        ? `M${ax},${ay} L${ax},${cy} L${ex},${cy} L${ex},${ey}`
        : `M${ax},${ay} L${ax},${cy - r} Q${ax},${cy} ${ax + sx * r},${cy} L${ex - sx * r},${cy} Q${ex},${cy} ${ex},${cy + r} L${ex},${ey}`;
      if (out) return pts;
      // reversed (shared -> box) for "reads"
      return Math.abs(ex - ax) < 2 * r
        ? `M${ex},${ey} L${ex},${cy} L${ax},${cy} L${ax},${ay}`
        : `M${ex},${ey} L${ex},${cy + r} Q${ex},${cy} ${ex - sx * r},${cy} L${ax + sx * r},${cy} Q${ax},${cy} ${ax},${cy - r} L${ax},${ay}`;
    };
    for (const c of conns) {
      if (c.ex === undefined) continue;
      // direction of travel: sends/updates go box -> target, everything else target -> box
      const out = c.dir === "send" || c.dir === "update";
      let best = null;
      if (c.corridor !== undefined) {
        const d = ortho(c, out);
        best = { d, n: crossings(d, c) };
      }
      for (const kf of best && !best.n ? [] : [1, 0.55, 1.7, 2.4]) {
        const dist = Math.hypot(c.ex - c.ax, c.ey - c.ay);
        const k = Math.max(28, dist / 2.4) * kf;
        const A = [c.ax, c.ay], A1 = [c.ax + c.adx * k, c.ay + c.ady * k], E1 = [c.ex + c.edx * k, c.ey + c.edy * k], E = [c.ex, c.ey];
        const pts = out ? [A, A1, E1, E] : [E, E1, A1, A];
        const d = `M${pts[0]} C${pts[1]} ${pts[2]} ${pts[3]}`;
        const n = crossings(d, c);
        if (!best || n < best.n) best = { d, n };
        if (!n) break;
      }
      const isMsg = !!c.channel;
      const path = svgEl("path", { d: best.d, class: `dz-arrow ${c.dir}`, "marker-end": `url(#dz-head-${isMsg ? "msg" : "state"})` });
      arrowSvg.append(path);
      const target = c.channel || (solo ? "the state" : "the shared state");
      let label;
      if (c.agg) {
        const n = c.actions.length;
        label = h("button.dz-label.dz-agg", { type: "button", class: c.dir,
          title: `${n} steps ${c.verb} ${target}: ${c.actions.join(", ")} - click for the list` }, `${c.verb} · ${n}${c.other ? " other" : ""} steps`);
        label.addEventListener("click", (ev) => { ev.stopPropagation(); listPopover(label, `${n} steps ${c.verb} ${target}`, c.actions, c.vars && c.vars.length ? (a) => (roles.get(a)[c.dir === "read" ? "reads" : "writes"] || []).filter((v) => c.vars.includes(v)).join(", ") : null); });
      } else {
        label = stepLink(c.action, { label: `${c.action}: ${c.verb}`, className: `dz-label ${c.dir}` });
        label.title = `${c.action} ${c.verb}${c.channel ? ` (${c.channel})` : c.vars ? ` (${c.vars.join(", ")})` : ""}; click to see what ${c.action} does`;
      }
      labelLayer.append(label);
      arrows.push({ path, label, box: c.box, action: c.action, actions: c.actions, agg: !!c.agg, channel: c.channel || null, vars: c.vars || null, dir: c.dir });
    }
    // labels: on the arrow, at the first spot that hits no other label or box (halo background)
    const len = new Map(arrows.map((a) => [a, a.path.getTotalLength()]));
    for (const a of arrows) {
      const w = a.label.offsetWidth, hgt = a.label.offsetHeight;
      const L = len.get(a);
      let spot = null;
      const free = (cx, cy) => {
        const r = { x: cx - w / 2, y: cy - hgt / 2, w, h: hgt };
        const hit = (o) => r.x < o.x + o.w && r.x + r.w > o.x && r.y < o.y + o.h && r.y + r.h > o.y;
        return !placed.some(hit) && !obstacles.some(([, o]) => hit(o)) ? r : null;
      };
      const ts = a.dir === "update" || a.dir === "read" ? [0.12, 0.2, 0.06, 0.28, 0.5, 0.42, 0.58] : [0.5, 0.42, 0.58, 0.34, 0.66, 0.26, 0.74, 0.18, 0.82];
      for (const t of ts) {
        const pt = a.path.getPointAtLength(t * L);
        spot = free(pt.x, pt.y);
        if (spot) break;
      }
      if (!spot) {
        const pt = a.path.getPointAtLength(0.5 * L);
        for (let i = 1; i <= 8 && !spot; i++) spot = free(pt.x, pt.y + (i % 2 ? 1 : -1) * Math.ceil(i / 2) * (hgt + 2)) ;
        if (!spot) spot = { x: pt.x - w / 2, y: pt.y - hgt / 2, w, h: hgt };
      }
      spot.x = Math.max(2, spot.x);
      spot.y = Math.max(2, spot.y);
      placed.push(spot);
      a.label.style.left = `${spot.x}px`;
      a.label.style.top = `${spot.y}px`;
    }
    applySelection();
  }

  const ro = new ResizeObserver(() => requestAnimationFrame(relayout));
  ro.observe(scroll);

  // -- selection -------------------------------------------------------------------------
  let sel = null;
  let ruleVars = null;

  function related(kind, name) {
    const out = { vars: new Set(), steps: new Set(), chans: new Set(), actors: new Set(), weakVars: new Set() };
    if (kind === "step") {
      const r = roles.get(name);
      out.steps.add(name);
      if (r) {
        (r.writes || []).forEach((v) => out.vars.add(v));
        (r.reads || []).forEach((v) => out.weakVars.add(v));
        [...(r.sends || []), ...(r.receives || []), ...(r.removes || [])].forEach((c) => out.chans.add(c));
        if (r.actor) out.actors.add(r.actor);
      }
    } else if (kind === "var") {
      const p = pieces.get(name);
      out.vars.add(name);
      if (p) {
        (p.modified_by || []).forEach((a) => out.steps.add(a));
        (p.read_by || []).forEach((a) => out.steps.add(a));
      }
    } else if (kind === "channel") {
      const c = channels.get(name);
      out.chans.add(name);
      if (c) [...(c.senders || []), ...(c.receivers || []), ...(c.removers || [])].forEach((a) => out.steps.add(a));
    } else if (kind === "actor") {
      out.actors.add(name);
      for (const p of design.state) if (p.owner === name) out.vars.add(p.variable);
      for (const r of design.actions) if (r.actor === name) out.steps.add(r.action);
    }
    return out;
  }

  function applySelection() {
    const rel = sel ? related(sel.kind, sel.name) : null;
    el.classList.toggle("has-sel", !!rel);
    for (const [v, c] of chipEls) {
      c.classList.toggle("on", !!rel && rel.vars.has(v));
      c.classList.toggle("weak", !!rel && rel.weakVars.has(v) && !rel.vars.has(v));
      c.classList.toggle("dim", !!rel && !rel.vars.has(v) && !rel.weakVars.has(v));
      c.classList.toggle("rule-hl", !!ruleVars && ruleVars.has(v));
    }
    for (const [a, list] of stepEls) for (const s of list) { if (s.classList.contains("dz-label")) continue; s.classList.toggle("on", !!rel && rel.steps.has(a)); s.classList.toggle("dim", !!rel && !rel.steps.has(a) && !s.classList.contains("dz-actor")); }
    for (const [c, e] of chanEls) { e.classList.toggle("on", !!rel && rel.chans.has(c)); e.classList.toggle("dim", !!rel && !rel.chans.has(c)); }
    for (const [n, b] of actorEls) b.classList.toggle("on", !!rel && rel.actors.has(n));
    // focus: every box that is not involved fades out
    const boxes = new Set(rel ? [...rel.actors, ...[...rel.steps].map((s) => roles.get(s)).filter(Boolean).map(boxKeyOf)] : []);
    for (const [k, n] of nodeOf) if (n.classList.contains("dz-box") && k !== "shared") n.classList.toggle("dim", !!rel && !boxes.has(k));
    for (const a of arrows) {
      const on = !!rel && ((sel.kind === "actor" && a.box === sel.name) || (a.actions.some((s) => rel.steps.has(s)) &&
        (a.channel ? rel.chans.has(a.channel) : sel.kind === "step" || (a.vars || []).some((v) => rel.vars.has(v) || rel.weakVars.has(v)))));
      for (const x of [a.path, a.label]) { x.classList.toggle("on", on); x.classList.toggle("dim", !!rel && !on); }
    }
    resetBtn.hidden = !sel;
    renderSide();
  }

  function select(kind, name) {
    sel = sel && sel.kind === kind && sel.name === name ? null : { kind, name };
    // a focused step / variable hidden behind "+N more" is shown
    const hiddenEl = sel && (kind === "var" ? [chipEls.get(name)] : kind === "step" ? stepEls.get(name) || [] : []).some((e) => e && e.hidden);
    if (hiddenEl && listOf.has(name) && listOf.get(name)._open) listOf.get(name)._open();
    relayout();
    if (!canvas.isConnected) applySelection();
  }
  function focusStep(a) { if (!(sel && sel.kind === "step" && sel.name === a)) select("step", a); }

  const chipsOf = (kind, list) => (list.length ? list.map((n) => (kind === "action" ? stepLink(n) : refChip(kind, n, ctx))) : null);
  const line = (label, content, empty) => h("div.wb-side-line", h("div.wb-side-label", label), h("div.dz-side-items", content && (!Array.isArray(content) || content.length) ? content : h("span.muted", empty || "—")));

  function renderSide() {
    clear(side);
    side.hidden = !sel;
    if (!sel) return;
    const { kind, name } = sel;
    side.append(h("div.wb-side-head", h("span.wb-side-kind", { step: "Step", var: "State", channel: "Message channel", actor: "Participant" }[kind]), h("strong", name),
      h("button.btn.sm.ghost", { onclick: () => select(kind, name), "aria-label": "Clear selection" }, "✕")));
    if (kind === "var") {
      const p = pieces.get(name) || {};
      append(side, [
        p.type_prose ? line("Holds", renderProse(p.type_prose, ctx)) : null,
        line("Belongs to", p.owner && actorNames.has(p.owner) ? `each member of ${p.owner} has its own copy` : "the whole system (shared)"),
        line("Changed by", chipsOf("action", p.modified_by || []), "nothing"),
        line("Read by", chipsOf("action", p.read_by || []), "nothing"),
        line("Checked by", chipsOf("def", p.checked_by || []), "⚠ no rule checks this"),
      ]);
    } else if (kind === "step") {
      const r = roles.get(name) || {};
      const ch = (list, f) => list.map((c) => h("div", h("code", c), " ", h("span.muted", f(c))));
      append(side, [
        line("Done by", r.actor && actorNames.has(r.actor) ? `a member of ${r.actor}${r.actor_param ? ` (called ${r.actor_param})` : ""}` : solo ? "the system" : "not one particular participant (e.g. the network or a stub)"),
        (r.sends || []).length ? line("Sends", ch(r.sends, () => "")) : null,
        (r.receives || []).length ? line("Receives", ch(r.receives, (c) => arrowVerb("recv", c, r, channels.get(c)).replace(/^\w+ /, ""))) : null,
        (r.removes || []).filter((c) => !(r.receives || []).includes(c)).length ? line(isLossStep(r) ? "Loses messages from" : "Removes from", ch(r.removes.filter((c) => !(r.receives || []).includes(c)), () => "")) : null,
        line("Changes", chipsOf("var", r.writes || []), "nothing"),
        line("Looks at", chipsOf("var", r.reads || []), "nothing"),
        h("div.row", stepLink(name, { label: `What does ${name} do?` })),
      ]);
    } else if (kind === "channel") {
      const c = channels.get(name) || {};
      const readers = (c.receivers || []).filter((a) => !(c.removers || []).includes(a));
      const takers = (c.receivers || []).filter((a) => (c.removers || []).includes(a));
      const lost = lossByChan.get(name) || [];
      append(side, [
        c.message_shape ? line("Messages", renderProse(c.message_shape, ctx)) : null,
        line("Sent by", chipsOf("action", c.senders || []), "nothing"),
        takers.length ? line("Received and removed by", chipsOf("action", takers)) : null,
        readers.length ? line("Read (left in place) by", chipsOf("action", readers)) : null,
        lost.length ? line("✕ Can be lost through", chipsOf("action", lost)) : null,
        line("Checked by", chipsOf("def", (pieces.get(name) || {}).checked_by || []), "⚠ no rule checks this"),
      ]);
    } else if (kind === "actor") {
      const a = design.actors.find((x) => x.name === name) || {};
      append(side, [
        line("Members in this model", (a.members || []).length ? a.members.join(", ") : null, "unknown"),
        line("Remembers", chipsOf("var", design.state.filter((p) => p.owner === name).map((p) => p.variable)), "nothing"),
        line("Can do", chipsOf("action", design.actions.filter((r) => r.actor === name).map((r) => r.action)), "nothing"),
        a.evidence ? h("p.small.muted", "Why this is a participant: ", h("code", a.evidence)) : null,
      ]);
    }
  }

  function highlightVars(vars) {
    ruleVars = vars && vars.size ? vars : null;
    applySelection();
  }

  // -- replay -----------------------------------------------------------------------------
  function setValues(values, changedVars) {
    for (const [v, c] of chipEls) {
      const val = c.querySelector(".dz-chip-val");
      val.textContent = values && v in values ? compactValue(values[v]) : "";
      c.classList.toggle("changed", !!changedVars && changedVars.has(v));
      c.classList.toggle("has-val", !!values && v in values);
    }
    for (const [ch, e] of chanEls) {
      const val = e.querySelector(".dz-chan-val");
      const v = values ? values[ch] : undefined;
      val.textContent = v && v.t === "set" ? `${v.v.length} message${v.v.length === 1 ? "" : "s"}` : v ? compactValue(v, 24) : "";
      e.classList.toggle("changed", !!changedVars && changedVars.has(ch));
    }
  }

  const allStepEls = () => [...stepEls.values()].flat();
  function clearReplay() {
    setValues(null, null);
    for (const b of actorEls.values()) b.classList.remove("acting");
    for (const s of allStepEls()) s.classList.remove("acting");
    relayout();
  }

  async function animateDot(action, channel, dir) {
    const arrow = arrows.find((a) => a.actions.includes(action) && a.channel === channel && (dir === "send" ? a.dir === "send" : a.dir !== "send"));
    if (!arrow || reducedMotion()) return;
    const path = arrow.path;
    const L = path.getTotalLength();
    const dot = svgEl("circle", { r: 6, class: `dz-dot ${dir === "send" ? "send" : "recv"}` });
    arrowSvg.append(dot);
    const t0 = performance.now();
    const dur = 450;
    await new Promise((resolve) => {
      const frame = (t) => {
        const k = Math.min(1, (t - t0) / dur);
        const e = k < 0.5 ? 2 * k * k : 1 - Math.pow(-2 * k + 2, 2) / 2;
        const pt = path.getPointAtLength(e * L);
        dot.setAttribute("cx", pt.x);
        dot.setAttribute("cy", pt.y);
        if (k < 1) requestAnimationFrame(frame);
        else resolve();
      };
      requestAnimationFrame(frame);
    });
    dot.remove();
  }

  /** Show state `values` reached by `event` (a TraceEvent), animating its sends/receives. */
  async function showStep(values, event) {
    for (const b of actorEls.values()) b.classList.remove("acting");
    for (const s of allStepEls()) s.classList.remove("acting");
    const changed = new Set();
    if (event) {
      for (const c of event.changes || []) changed.add(c.variable);
      for (const [ch] of [...(event.sent || []), ...(event.taken || [])]) changed.add(ch);
      if (event.actor && actorEls.has(event.actor)) actorEls.get(event.actor).classList.add("acting");
      const base = event.action ? String(event.action).replace(/\(.*$/, "") : null;
      for (const s of (base && stepEls.get(base)) || []) if (!s.classList.contains("dz-label")) s.classList.add("acting");
      const dots = [];
      for (const [ch] of event.taken || []) dots.push(animateDot(base, ch, "recv"));
      for (const ch of readOnlyReceives(design, event)) dots.push(animateDot(base, ch, "recv"));
      for (const [ch] of event.sent || []) dots.push(animateDot(base, ch, "send"));
      await Promise.all(dots);
    }
    setValues(values, changed);
    // Keyed changes: put the changed entry first so it is visible even when the chip is truncated.
    for (const c of event ? event.changes || [] : []) {
      const chipEl = chipEls.get(c.variable);
      const v = values ? values[c.variable] : null;
      if (chipEl && c.key && v && v.t === "fn" && v.v.length > 1) {
        const rest = v.v.filter(([k]) => formatValue(k) !== c.key).map(([k, x]) => `${formatValue(k)}=${formatValue(x)}`);
        chipEl.querySelector(".dz-chip-val").textContent = cut([`${c.key}=${formatValue(c.after)}`, ...rest].join(" "), 30);
      }
    }
    relayout();
  }

  function clearSelection() {
    sel = null;
    relayout();
    applySelection();
  }

  renderSide();
  requestAnimationFrame(relayout);
  return { design, el, select, clearSelection, highlightVars, showStep, clearReplay, redraw: relayout, canvas };
}

/**
 * Replay controls for one run.  run = {trace, events, label}.
 */
export function createPlayer(wb, run, { onClose } = {}) {
  let i = 0;
  let playing = false;
  let token = 0;
  const label = h("div.player-label");
  const stepSlot = h("span.player-step");
  const absLabel = h("div.player-abs", { hidden: !(run.abstract && run.abstract.length) });
  const counter = h("span.player-count");
  const playBtn = h("button.btn.sm", { onclick: () => (playing ? pause() : play()), "aria-label": "Play" }, "▶ Play");
  const events = run.events || [];
  const trace = run.trace || [];
  const n = trace.length;
  const evFor = (k) => events.find((e) => e.index === k) || events[k] || null;

  async function show(k) {
    i = Math.max(0, Math.min(n - 1, k));
    const st = trace[i];
    counter.textContent = `step ${i} of ${n - 1}`;
    const ev = evFor(i);
    stepSlot.replaceChildren(ev && ev.action && i > 0 ? stepLink(ev.action, { label: `What is “${String(ev.action).replace(/\(.*$/, "")}”?` }) : "");
    label.textContent = st && st.kind && st.kind !== "state" ? (st.kind === "back_to_state" ? `…then back to state ${st.back_to}, forever.` : "…then nothing happens any more.") : describeEvent(ev, wb.design);
    if (run.abstract && run.abstract.length) {
      const a = run.abstract.find((x) => x.index === (st && st.index)) || run.abstract[i];
      const d = run.describeAbstract ? run.describeAbstract(a, i === 0) : null;
      clear(absLabel);
      if (i === 0 && a) absLabel.append(h("span.abs-tag", `What ${run.abstractModule || "the simple spec"} sees`), " starts.");
      else if (d) absLabel.append(h("span.abs-tag", `What ${run.abstractModule || "the simple spec"} sees`), " ", d.text);
      absLabel.classList.toggle("invisible", !!d && !d.visible);
    }
    if (st && st.kind === "state") await wb.showStep(st.values, i === 0 ? null : ev);
  }

  async function play() {
    playing = true;
    playBtn.textContent = "❚❚ Pause";
    const my = ++token;
    if (i >= n - 1) await show(0);
    while (playing && my === token && i < n - 1) {
      await sleep(reducedMotion() ? 900 : 700);
      if (!playing || my !== token) break;
      await show(i + 1);
    }
    if (my === token) pause();
  }

  function pause() {
    playing = false;
    token++;
    playBtn.textContent = "▶ Play";
  }

  const bar = h("div.player", { role: "group", "aria-label": "Replay controls" },
    h("span.player-title", run.label || "Replay"),
    h("button.btn.sm", { onclick: () => { pause(); show(0); }, title: "Back to the start", "aria-label": "Restart" }, "↺"),
    h("button.btn.sm", { onclick: () => { pause(); show(i - 1); }, title: "Previous step", "aria-label": "Previous step" }, "◀"),
    playBtn,
    h("button.btn.sm", { onclick: () => { pause(); show(i + 1); }, title: "Next step", "aria-label": "Next step" }, "▶|"),
    counter,
    stepSlot,
    h("span.grow"),
    h("button.btn.sm.ghost", { onclick: () => { pause(); wb.clearReplay(); if (onClose) onClose(); }, title: "Stop the replay" }, "✕"),
    label, absLabel);
  show(0);
  return { el: bar, play, pause, show };
}

/**
 * Deterministic flow layout of a DesignModel.
 *  - Participants (columns): every actor, plus one column "step:<Name>" for each step that is not
 *    done by an actor (except message-loss steps, see isLossStep, which are drawn on channels).
 *  - order: start = first participant (actors first, spec order) with a step that sends without
 *    receiving (an initiator); else the first that sends; then BFS along
 *    participant -sends-> channel -received by-> participant; unreached ones appended in order.
 *  - channels: {lane: "top"|"bottom"|"under"|"loose", from, to, at} - forward channels (sender
 *    column left of receiver) in the top lane, backward (reply) channels in the bottom lane,
 *    same-column / one-sided channels under that column, unconnected ones loose.
 */
export const ENV = "__env__";

export function computeFlowLayout(design, boxKey = null) {
  const actorSet = new Set(design.actors.map((a) => a.name));
  const keyOf = boxKey || ((r) => (r.actor && actorSet.has(r.actor) ? r.actor : `step:${r.action}`));
  const roles = design.actions.filter((r) => !isLossStep(r)).map((r) => ({ ...r, actor: keyOf(r) }));
  const participants = [...new Set([...design.actors.map((a) => a.name), ...roles.map((r) => r.actor).filter((k) => !actorSet.has(k))])];
  const sendersOf = new Map(), receiversOf = new Map();
  for (const c of design.channels) { sendersOf.set(c.variable, []); receiversOf.set(c.variable, []); }
  const add = (m, ch, p) => { if (m.has(ch) && !m.get(ch).includes(p)) m.get(ch).push(p); };
  for (const r of roles) {
    for (const ch of r.sends || []) add(sendersOf, ch, r.actor);
    for (const ch of r.receives || []) add(receiversOf, ch, r.actor);
    for (const ch of r.removes || []) if (!(r.receives || []).includes(ch)) add(receiversOf, ch, r.actor);
  }
  const initiators = participants.filter((a) => roles.some((r) => r.actor === a && (r.sends || []).length && !(r.receives || []).length));
  const senders = participants.filter((a) => roles.some((r) => r.actor === a && (r.sends || []).length));
  const start = initiators[0] || senders[0] || participants[0];
  const order = [];
  const queue = start ? [start] : [];
  while (queue.length) {
    const a = queue.shift();
    if (order.includes(a)) continue;
    order.push(a);
    for (const c of design.channels) {
      if (!sendersOf.get(c.variable).includes(a)) continue;
      for (const b of receiversOf.get(c.variable)) if (!order.includes(b) && !queue.includes(b)) queue.push(b);
    }
  }
  for (const a of participants) if (!order.includes(a)) order.push(a);
  const rank = new Map(order.map((a, i) => [a, i]));
  const byRank = (list) => [...list].sort((x, y) => rank.get(x) - rank.get(y));
  const channels = new Map();
  for (const c of design.channels) {
    const ss = byRank(sendersOf.get(c.variable));
    const rs = byRank(receiversOf.get(c.variable));
    const s0 = ss.length ? rank.get(ss[0]) : null;
    const rOther = rs.filter((a) => rank.get(a) !== s0);
    const r0 = rOther.length ? rank.get(rOther[0]) : rs.length ? rank.get(rs[0]) : null;
    if (s0 !== null && r0 !== null && s0 !== r0) channels.set(c.variable, { lane: s0 < r0 ? "top" : "bottom", from: s0, to: r0 });
    else if (s0 !== null || r0 !== null) channels.set(c.variable, { lane: "under", at: s0 !== null ? s0 : r0 });
    else channels.set(c.variable, { lane: "loose" });
  }
  return { order, channels };
}

/** Plain-English caption bullets for the design. */
export function designCaption(design) {
  const items = [];
  if (design.actors.length) {
    items.push(`${design.actors.length === 1 ? "One kind" : `${design.actors.length} kinds`} of participant: ${joinWords(design.actors.map((a) => `${a.name}${a.members.length ? ` (${a.members.join(", ")})` : ""}`))}.`);
  } else {
    items.push("No separate participants were found: the model describes one system as a whole.");
  }
  for (const c of design.channels) {
    const lost = design.actions.filter((r) => isLossStep(r) && (r.removes || []).includes(c.variable)).map((r) => r.action);
    items.push(`Messages travel through ${c.variable}: sent by ${joinWords(c.senders || []) || "nothing"}, received by ${joinWords(c.receivers || []) || "nothing"}${lost.length ? `; they can be lost (${joinWords(lost)})` : ""}.`);
  }
  const unchecked = design.state.filter((p) => !(p.checked_by || []).length).map((p) => p.variable);
  const total = design.state.length;
  if (total) items.push(unchecked.length ? `${unchecked.length} of ${total} pieces of state are not checked by any rule: ${joinWords(unchecked)}.` : `Every piece of state is checked by at least one rule.`);
  const env = design.actors.length ? design.actions.filter((a) => !a.actor).map((a) => a.action) : [];
  if (env.length) items.push(`Steps not done by one particular participant: ${joinWords(env)}.`);
  for (const note of design.notes || []) items.push(note);
  return h("ul.wb-caption", items.map((t) => h("li", t)));
}

/** Small fixed mini-map shown while hovering a rule when the main diagram is out of view. */
export function createMiniMap(design) {
  const el = h("div.wb-mini", { hidden: true, "aria-hidden": "true" });
  const chips = new Map();
  const head = h("div.wb-mini-head");
  el.append(head);
  const groups = [...design.actors.map((a) => a.name), null];
  for (const g of groups) {
    const ps = design.state.filter((p) => (g ? p.owner === g : !p.owner || !design.actors.some((a) => a.name === p.owner)));
    if (!ps.length) continue;
    const box = h("div.wb-mini-box", h("div.wb-mini-title", g || (design.actors.length ? "Shared state" : "State of the system")));
    for (const p of ps) {
      const c = h("span.wb-mini-chip", { class: (p.checked_by || []).length ? "covered" : "uncovered" }, p.variable);
      chips.set(p.variable, c);
      box.append(c);
    }
    el.append(box);
  }
  document.body.append(el);
  return {
    show(rule, vars) {
      head.textContent = `What ${rule} checks`;
      for (const [v, c] of chips) c.classList.toggle("on", vars.has(v));
      el.hidden = false;
    },
    hide() { el.hidden = true; },
    destroy() { el.remove(); },
  };
}
