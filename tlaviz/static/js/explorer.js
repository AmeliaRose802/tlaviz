// "Explorer" tab: interactive step-by-step simulation driven by TLC.
import { post } from "./api.js";
import { h, clear, toast, isTyping, actionBase, debounce } from "./util.js";
import { renderVarTable, changedVars, canon, formatValue, shortState } from "./values.js";
import { createDiagram } from "./markdown.js";
import { renderProse } from "./prose.js";
import { stepLink } from "./step-popover.js";

export function mmdEscape(s) {
  return String(s)
    .replace(/#/g, "#35;")
    .replace(/"/g, "#quot;")
    .replace(/</g, "#lt;")
    .replace(/>/g, "#gt;")
    .replace(/\|/g, "#124;")
    .replace(/[\r\n]+/g, " ");
}

export function createExplorer(app, panel) {
  let history = []; // [{values, action, key}]
  let initChoices = null; // list of init states when choosing
  let successors = null; // current successors list | null while loading
  let succError = null;
  let busy = false;
  let abort = false;
  let onlyChanged = false;
  let note = "";
  const succCache = new Map(); // canon(values) -> successors
  const visited = new Map(); // key -> {n, values}
  const edges = new Map(); // "a|b|action" -> {from, to, action}
  let seq = 0;

  const restartBtn = h("button.btn", { title: "Start again from the initial states", onclick: () => restart() }, "⟲ Restart");
  const undoBtn = h("button.btn", { title: "Undo last step (u / Backspace)", onclick: () => undo() }, "↶ Undo");
  const randBtn = h("button.btn", { title: "Take a random enabled action (r)", onclick: () => randomSteps(1) }, "⚄ Random step");
  const nInput = h("input", { type: "number", min: 1, max: 10000, value: 10, "aria-label": "Number of random steps" });
  const runNBtn = h("button.btn", { title: "Run N random steps (stops at deadlock)", onclick: () => randomSteps(Number(nInput.value) || 1) }, "» Run");
  const stopBtn = h("button.btn.danger", { hidden: true, onclick: () => { abort = true; } }, "■ Stop");
  const info = h("span.small.muted", "");
  const toolbar = h("div.toolbar", restartBtn, undoBtn, h("span.sep"), randBtn, h("span.field", nInput, "steps"), runNBtn, stopBtn, h("span.grow"), info);
  const body = h("div.explorer");
  panel.append(toolbar, body);

  const timeline = h("nav.timeline", { "aria-label": "History" });
  const stateCard = h("section.card");
  const succCard = h("section.card");
  const graphBody = h("div.card-body");
  const graphCard = h("section.card.full", h("div.card-head", "Visited states", h("span.grow"), h("span.small.muted", "current state highlighted; edges are actions taken")), graphBody);
  body.append(h("div.full", timeline), stateCard, succCard, graphCard);

  const params = () => app.specParams();
  const current = () => history[history.length - 1];
  const varOrder = () => (app.rootModule ? (app.rootModule.variables || []).map((v) => v.name) : []);

  function remember(values) {
    const key = canon(values);
    if (!visited.has(key)) visited.set(key, { n: visited.size, values });
    return key;
  }

  function reset() {
    history = [];
    initChoices = null;
    successors = null;
    succError = null;
    succCache.clear();
    visited.clear();
    edges.clear();
    note = "";
  }

  async function restart() {
    reset();
    const my = ++seq;
    busy = true;
    render();
    try {
      const data = await post("/api/explore/init", params());
      if (my !== seq) return;
      busy = false;
      const states = data.states || [];
      if (states.length === 1) {
        push(states[0].values, null);
        return;
      }
      initChoices = states;
      successors = states.map((s) => ({ action: "Init", values: s.values, label: s.label }));
    } catch (e) {
      if (my !== seq) return;
      busy = false;
      succError = e.message;
    }
    render();
  }

  function startFrom(values, why) {
    seq++;
    busy = false;
    reset();
    note = why || "";
    push(values, null);
  }

  async function fetchSuccessors(values) {
    const key = canon(values);
    if (succCache.has(key)) return succCache.get(key);
    const data = await post("/api/explore/next", { ...params(), state: { values } });
    succCache.set(key, data.successors || []);
    return data.successors || [];
  }

  async function loadSuccessors() {
    const cur = current();
    if (!cur) return;
    const my = ++seq;
    successors = null;
    succError = null;
    render();
    try {
      const list = await fetchSuccessors(cur.values);
      if (my !== seq) return;
      successors = list;
    } catch (e) {
      if (my !== seq) return;
      succError = e.message;
    }
    render();
  }

  function push(values, action) {
    const prev = current();
    const key = remember(values);
    if (prev) edges.set(`${prev.key}|${key}|${action}`, { from: prev.key, to: key, action });
    history.push({ values, action, key });
    initChoices = null;
    loadSuccessors();
  }

  function take(i) {
    if (busy || !successors || !successors[i]) return;
    const s = successors[i];
    if (initChoices) {
      initChoices = null;
      push(s.values, null);
    } else {
      push(s.values, s.action);
    }
  }

  function undo() {
    if (busy || history.length <= 1) return;
    history.pop();
    loadSuccessors();
  }

  function jump(i) {
    if (busy || i >= history.length - 1) return;
    history = history.slice(0, i + 1);
    loadSuccessors();
  }

  async function randomSteps(n) {
    if (busy) return;
    if (!current() && !initChoices) await restart();
    busy = true;
    abort = false;
    stopBtn.hidden = false;
    let taken = 0;
    try {
      for (let i = 0; i < n && !abort; i++) {
        let list;
        if (initChoices) {
          list = successors;
        } else {
          info.textContent = `random step ${i + 1}/${n}…`;
          list = await fetchSuccessors(current().values);
        }
        if (!list.length) {
          toast(`Stopped after ${taken} step(s): no enabled action (deadlock)`, "error");
          break;
        }
        const pick = list[Math.floor(Math.random() * list.length)];
        const prev = current();
        const key = remember(pick.values);
        if (initChoices) { initChoices = null; history.push({ values: pick.values, action: null, key }); }
        else {
          edges.set(`${prev.key}|${key}|${pick.action}`, { from: prev.key, to: key, action: pick.action });
          history.push({ values: pick.values, action: pick.action, key });
        }
        taken++;
        if (n > 1 && i % 5 === 4) render();
      }
    } catch (e) {
      toast(`Random run failed: ${e.message}`, "error");
    } finally {
      busy = false;
      stopBtn.hidden = true;
      await loadSuccessors();
    }
  }

  // -- rendering --------------------------------------------------------------------

  function definitionFor(action) {
    const idx = app.definitionIndex();
    const hit = idx.get(actionBase(action));
    return hit ? hit.def : null;
  }

  function renderTimeline() {
    clear(timeline);
    if (note) timeline.append(h("span.chip.accent", { title: "starting point" }, note), h("span.crumb-sep", "▸"));
    history.forEach((st, i) => {
      if (i) timeline.append(h("span.crumb-sep", "→"));
      const label = i === 0 ? "0 · Init" : `${i} · ${st.action || "?"}`;
      timeline.append(h("button.crumb", { class: i === history.length - 1 ? "current" : "", title: i === history.length - 1 ? "current state" : "Go back to this state", "aria-current": i === history.length - 1 ? "step" : undefined, onclick: () => jump(i) }, label));
    });
    const last = timeline.lastElementChild;
    if (last) last.scrollIntoView({ block: "nearest", inline: "end" });
  }

  function renderState() {
    clear(stateCard);
    const cur = current();
    const prev = history.length > 1 ? history[history.length - 2] : null;
    stateCard.append(
      h(
        "div.card-head",
        cur ? `Current state (after ${history.length - 1} step${history.length === 2 ? "" : "s"}${cur.action ? ", last: " + cur.action : ""})` : "Current state",
        h("span.grow"),
        cur && prev ? h("label.check.small", { style: { fontWeight: 400 } }, h("input", { type: "checkbox", checked: onlyChanged, onchange: (ev) => { onlyChanged = ev.target.checked; renderState(); } }), "Only changed") : null,
      ),
    );
    if (!cur) {
      stateCard.append(h("div.card-body.muted", initChoices ? `${initChoices.length} initial states — pick one on the right.` : busy ? "Computing initial states…" : "Press Restart to compute the initial states."));
      return;
    }
    stateCard.append(renderVarTable(cur.values, { prev: prev ? prev.values : null, order: varOrder(), onlyChanged, showPrev: false }));
  }

  function diffLines(from, to) {
    const changed = changedVars(from, to);
    return changed.map((v) => {
      const a = from && v in from ? formatValue(from[v]) : "—";
      const b = to && v in to ? formatValue(to[v]) : "—";
      const cut = (s) => (s.length > 70 ? s.slice(0, 67) + "…" : s);
      return h("div", h("strong", v), ": ", h("span", cut(a)), h("span.arrow", " → "), h("span.new", cut(b)));
    });
  }

  function primedChips(primed, changed) {
    if (!primed.length) return null;
    const title = `Variables this action may modify (static analysis): ${primed.join(", ")}`;
    if (primed.length <= 8) return h("span", { title }, primed.map((v) => h("span.chip", { class: changed.has(v) ? "changed" : "" }, v)));
    const hit = primed.filter((v) => changed.has(v));
    return h("span", { title }, hit.map((v) => h("span.chip.changed", v)), h("span.chip", `+${primed.length - hit.length} may change`));
  }

  function englishSummary(action) {
    if (initChoices || !action) return null;
    const rs = app.reviewStatic;
    const a = rs && rs.actions && rs.actions[actionBase(action)];
    if (!a || !a.summary) return null;
    const ctx = { onRef: (k, n, el) => app.views.review && app.views.review.openRef(k, n, el) };
    return h("span.succ-summary", renderProse(a.summary, ctx));
  }

  function renderSuccessors() {
    clear(succCard);
    const cur = current();
    const count = successors ? successors.length : null;
    succCard.append(h("div.card-head", initChoices ? "Choose a starting state" : "What can happen next", h("span.grow"), count !== null ? h("span.chip", `${count} choice${count === 1 ? "" : "s"}`) : null));
    if (succError) {
      succCard.append(h("div.card-body", h("div.error-box", succError), h("button.btn", { style: { marginTop: "8px" }, onclick: () => (cur ? loadSuccessors() : restart()) }, "⟳ Retry")));
      return;
    }
    if (!successors) {
      if (busy || cur) succCard.append(h("div.loading-overlay", h("span.spinner"), "Working out what can happen next…"));
      else succCard.append(h("div.card-body", h("button.btn.primary", { onclick: () => restart() }, "▶ Start from Init")));
      return;
    }
    if (!successors.length) {
      succCard.append(
        h(
          "div.banner.err.deadlock",
          h("span.banner-icon", "⛔"),
          h("div", h("div.banner-title", "Nothing can happen any more (deadlock)"), h("div.small", "No successor state exists. Unless this is an intended terminal state, TLC reports it as a deadlock.")),
        ),
      );
      return;
    }
    if (initChoices) {
      const list = h("div.succ-list", { role: "list" });
      successors.forEach((s, i) => list.append(h("button.succ", { role: "listitem", onclick: () => take(i), disabled: busy },
        h("span.key", i < 9 ? h("kbd", String(i + 1)) : null), h("span.succ-action", `Starting state ${i + 1}`), h("span.succ-diff", h("div", shortState(s.values, 140))))));
      succCard.append(list);
      return;
    }
    // Group the choices by step; show what all choices of a step have in common once, and
    // only what distinguishes each choice on its line.
    const groups = [];
    successors.forEach((s, i) => {
      const base = actionBase(s.action) || "(unnamed step)";
      let g = groups.find((x) => x.base === base);
      if (!g) groups.push((g = { base, items: [] }));
      g.items.push({ s, i, changes: stepChanges(cur.values, s.values) });
    });
    const list = h("div.succ-groups", { role: "list" });
    for (const g of groups) {
      const sigCount = new Map();
      for (const it of g.items) for (const c of new Set(it.changes.map((c) => c.sig))) sigCount.set(c, (sigCount.get(c) || 0) + 1);
      const common = g.items[0].changes.filter((c) => g.items.length > 1 && sigCount.get(c.sig) === g.items.length);
      const commonSigs = new Set(common.map((c) => c.sig));
      const def = definitionFor(g.base);
      const head = h("div.succ-group-head",
        h("span.succ-action", stepLink(g.base)),
        g.items.length > 1 ? h("span.chip", `${g.items.length} choices`) : null,
        englishSummary(g.base));
      const box = h("div.succ-group", { role: "group", "aria-label": `${g.base}: ${g.items.length} choice(s)` }, head);
      if (common.length) box.append(h("div.succ-common", h("span.faint", "every choice: "), common.map((c, k) => [k ? h("span.faint", " · ") : null, c.text])));
      for (const it of g.items) {
        const own = it.changes.filter((c) => !commonSigs.has(c.sig));
        let label;
        if (it.s.step_label) {
          label = h("span.succ-label", { title: it.s.label_from_template ? "label written by the spec author" : "the exact values this step was taken with" }, it.s.step_label,
            it.s.label_from_template ? h("span.author-mark", { "aria-label": "label written by the spec author" }, " ✎") : null);
        } else if (own.length) {
          label = h("span.succ-label", own.slice(0, 3).map((c, k) => [k ? h("span.faint", " · ") : null, c.text]), own.length > 3 ? h("span.faint", ` · +${own.length - 3} more`) : null);
        } else if (it.changes.length) {
          label = h("span.succ-label", g.items.length > 1 ? h("span.faint", "same changes as above") : it.changes.slice(0, 3).map((c, k) => [k ? h("span.faint", " · ") : null, c.text]));
        } else label = h("span.succ-label.faint", "no effect in this state");
        const details = h("details.succ-more", h("summary", "details"), h("div.succ-full", renderVarTable(it.s.values, { prev: cur.values, onlyChanged: true, order: varOrder() })));
        details.addEventListener("click", (ev) => ev.stopPropagation());
        const row = h("div.succ-choice", { role: "listitem", class: !it.changes.length ? "stutter" : "" },
          h("button.succ-take", { onclick: () => take(it.i), disabled: busy, title: def && def.doc ? def.doc : `Take this ${g.base} step` },
            h("span.key", it.i < 9 ? h("kbd", String(it.i + 1)) : h("span.faint", "·")), label),
          details);
        box.append(row);
      }
      list.append(box);
    }
    succCard.append(list);
  }

  /** Fine-grained, friendly changes between two states: [{sig, text}] (one per changed entry). */
  function stepChanges(from, to) {
    const out = [];
    for (const v of changedVars(from, to)) {
      const a = from ? from[v] : undefined, b = to ? to[v] : undefined;
      if (a && b && a.t === "set" && b.t === "set") {
        const ak = new Set(a.v.map(canon)), bk = new Set(b.v.map(canon));
        const added = b.v.filter((x) => !ak.has(canon(x))), removed = a.v.filter((x) => !bk.has(canon(x)));
        for (const x of added) out.push({ sig: `${v}+${canon(x)}`, text: h("span", h("strong", v), " gets ", h("span.new", formatValue(x, 70))) });
        for (const x of removed) out.push({ sig: `${v}-${canon(x)}`, text: h("span", h("strong", v), " loses ", h("span.old", formatValue(x, 70))) });
        continue;
      }
      const parts = entryDiff(v, a, b, 0);
      for (const [path, x, y] of parts) {
        out.push({ sig: `${path}=${canon(y)}`, text: h("span", h("strong", path), " ", x !== undefined ? [h("span.old", formatValue(x, 40)), h("span.arrow", " → ")] : null, y === undefined ? h("span.old", "(removed)") : h("span.new", formatValue(y, 60))) });
      }
    }
    return out;
  }

  function entryDiff(path, a, b, depth) {
    if (canon(a) === canon(b)) return [];
    const keyed = (v) => {
      if (!v || typeof v !== "object") return null;
      if (v.t === "record") return new Map(v.v.map(([k, x]) => [`.${k}`, x]));
      if (v.t === "fn") return new Map(v.v.map(([k, x]) => [`[${formatValue(k)}]`, x]));
      return null;
    };
    const ka = keyed(a), kb = keyed(b);
    if (depth > 3 || !ka || !kb || a.t !== b.t) return [[path, a, b]];
    const out = [];
    for (const k of new Set([...ka.keys(), ...kb.keys()])) out.push(...entryDiff(path + k, ka.get(k), kb.get(k), depth + 1));
    return out.length > 6 ? [[path, a, b]] : out;
  }

  const renderGraph = debounce(() => {
    if (panel.hidden) return;
    clear(graphBody);
    if (!visited.size) {
      graphBody.append(h("div.muted.small", "Visited states will appear here."));
      return;
    }
    const cur = current();
    const nodes = [...visited.entries()].sort((a, b) => a[1].n - b[1].n);
    const keep = new Set(nodes.slice(-80).map(([k]) => k));
    const onPath = new Set(history.map((s) => s.key));
    const lines = ["flowchart LR"];
    for (const [k, v] of nodes) {
      if (!keep.has(k)) continue;
      const short = shortState(v.values, 46);
      lines.push(`  s${v.n}["S${v.n}<br/>${mmdEscape(short)}"]`);
    }
    for (const e of edges.values()) {
      if (!keep.has(e.from) || !keep.has(e.to)) continue;
      lines.push(`  s${visited.get(e.from).n} -->|"${mmdEscape(actionBase(e.action) || "step")}"| s${visited.get(e.to).n}`);
    }
    lines.push("  classDef cur fill:#4f46e5,stroke:#312e81,color:#fff,stroke-width:3px");
    lines.push("  classDef path stroke:#4f46e5,stroke-width:2px");
    const pathIds = [...onPath].filter((k) => keep.has(k) && (!cur || k !== cur.key)).map((k) => `s${visited.get(k).n}`);
    if (pathIds.length) lines.push(`  class ${pathIds.join(",")} path`);
    if (cur && keep.has(cur.key)) lines.push(`  class s${visited.get(cur.key).n} cur`);
    if (visited.size > keep.size) graphBody.append(h("div.small.muted", `Showing the ${keep.size} most recently discovered of ${visited.size} visited states.`));
    graphBody.append(createDiagram(lines.join("\n"), { title: "visited states" }));
  }, 250);

  function render() {
    if (!app.spec) {
      clear(body);
      body.append(h("div.empty.full", h("div.big", "▶"), "Select a spec to explore it."));
      return;
    }
    if (!body.contains(timeline)) {
      clear(body);
      body.append(h("div.full", timeline), stateCard, succCard, graphCard);
    }
    undoBtn.disabled = busy || history.length <= 1;
    restartBtn.disabled = busy && !stopBtn.hidden;
    randBtn.disabled = busy;
    runNBtn.disabled = busy;
    info.textContent = history.length ? `depth ${history.length - 1} · ${visited.size} visited state(s)` : "";
    renderTimeline();
    renderState();
    renderSuccessors();
    renderGraph();
  }

  let started = false;
  app.on("spec", () => { reset(); started = false; seq++; busy = false; render(); if (!panel.hidden && app.spec) { started = true; restart(); } });
  app.on("analysis", () => { if (!panel.hidden) render(); });
  app.on("review-static", () => { if (!panel.hidden) render(); });
  app.on("theme", () => renderGraph());
  app.on("notation", () => render());

  render();
  return {
    startFrom(values, why) { started = true; startFrom(values, why); },
    onShow() {
      if (!started && app.spec) { started = true; restart(); }
      else render();
    },
    onKey(ev) {
      if (isTyping(ev) || ev.ctrlKey || ev.metaKey || ev.altKey) return;
      if (/^[1-9]$/.test(ev.key)) { take(Number(ev.key) - 1); ev.preventDefault(); }
      else if (ev.key === "u" || ev.key === "Backspace") { undo(); ev.preventDefault(); }
      else if (ev.key === "r") { randomSteps(1); ev.preventDefault(); }
    },
  };
}
