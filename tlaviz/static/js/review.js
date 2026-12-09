// "Review" tab: a plain-English review of a (possibly AI-generated) model for
// engineers who do not read TLA+.  Data comes from /api/review/static (fast,
// no TLC), /api/review/run (model checker job), /api/witness and /api/explain.
import { get, post } from "./api.js";
import { h, append, clear, toast, fmtInt, fmtDuration, basename, stem, actionBase, debounce } from "./util.js";
import { formatValue, renderValue, renderVarTable, changedVars, canon } from "./values.js";
import { renderProse, renderInlineMarkup, openPopover, highlightTla, refChip, plainText } from "./prose.js";
import { createDiagram, scrollToEl } from "./markdown.js";
import { createProofViews } from "./review-proofs.js";
import { createWhiteboard, createPlayer, designCaption, createMiniMap } from "./design.js";
import { setStepContext, stepLink, openStepPopover, enhanceStepTexts } from "./step-popover.js";
import { guaranteesHero, notGuaranteed, matrixBlock, modelSummary, ruleHeader, firstSentence, moreThanFirst, KIND_LABEL } from "./guarantees.js";
import { refinementPanel, sideBySide, mappingSummary, correspondenceBlock, refinementTrustQuestion, describeAbstract, claimStatus } from "./refine.js";

const SEV = {
  error: { icon: "✖", label: "Problem", cls: "sev-error" },
  warning: { icon: "!", label: "Check this", cls: "sev-warning" },
  info: { icon: "i", label: "Note", cls: "sev-info" },
  ok: { icon: "✓", label: "Good", cls: "sev-ok" },
};
// ReviewReport.action_coverage = number of times the step was taken while exploring every
// reachable state (TLC coverage "found" column; see review_types.py).
const COVERAGE_LABEL = (n) => `taken ${fmtInt(n)} time${n === 1 ? "" : "s"}`;
const COVERAGE_TITLE = "How many times the model checker took this step while exploring every reachable state (0 = it can never happen)";
const SEV_ORDER = { error: 0, warning: 1, info: 2, ok: 3 };

export const GLOSSARY = [
  ["State", "A snapshot of all the model's variables at one moment, e.g. “big = 3, small = 0”."],
  ["Step (TLA+: action)", "One thing that can happen to move the system from one state to the next, e.g. “fill the big jug”. Each step has conditions (When) and effects (Then)."],
  ["Rule (TLA+: invariant)", "Something that must be true in every state the system can ever reach. The model checker tries every reachable state to find one that breaks it."],
  ["Eventually-rule (TLA+: temporal property)", "Something that must eventually happen, or keep happening, e.g. “every request eventually gets a reply”."],
  ["Reachable state", "A state you can get to from the start by taking allowed steps. Rules are only checked on reachable states."],
  ["Model (the .tla file)", "The description of the system: its state, its steps and the rules it must follow."],
  ["Setup (a .cfg file)", "A setup is one .cfg file: the sizes and the rules the model checker uses. The model itself (the .tla file) is the same in every setup; results only hold for that setup's sizes."],
  ["Proof", "A TLAPS proof covers every size of the system, not just one setup's sizes."],
  ["Model value", "A placeholder name such as g1 or c2 that stands for “some server” or “some client”. It only equals itself."],
  ["Counterexample", "A step-by-step story, found by the model checker, that ends in a state breaking a rule."],
  ["Vacuous rule", "A rule of the form “if A then B” where A never happens. It is always true, so it checks nothing."],
  ["Deadlock", "A state where no step is possible any more. Usually a bug unless the system is meant to stop."],
  ["Reading TLA+ code (hover any symbol in a code block)", "\\E x \\in S : P = there is some x in S for which P holds · \\A x \\in S : P = P holds for every x in S · /\\ = and · \\/ = or · ~ = not · => = if … then · x' = the value of x after the step · UNCHANGED x = x stays the same · <<>> = empty list · [k |-> v] = a record / map · # or /= = does not equal · [] = always · <> = eventually"],
];

export function openGlossary(anchor) {
  openPopover(anchor, "What do these words mean?", () =>
    h("dl.glossary", GLOSSARY.map(([t, d]) => [h("dt", t), h("dd", d)])),
  );
}

function sevChip(sev, text) {
  const s = SEV[sev] || SEV.info;
  return h("span.sev-chip", { class: s.cls }, h("span.sev-icon", { "aria-hidden": "true" }, s.icon), text || s.label);
}

function joinChips(list) {
  const out = [];
  list.forEach((c, i) => {
    if (i) out.push(i === list.length - 1 ? " and " : ", ");
    out.push(c);
  });
  return out;
}

const cut = (s, n = 70) => (s.length > n ? s.slice(0, n - 1) + "…" : s);
const domId = (kind, name) => `rv-${kind}-${String(name).replace(/[^\w-]/g, "_")}`;

export function createReview(app, panel) {
  let S = null; // /api/review/static payload
  let sErr = null;
  let models = null;
  let run = null; // {job, state, progress, report, story, markdown, error}
  let pollTimer = null;
  const witnesses = new Map(); // action -> {state, result, story, error}
  let explainCache = new Map(); // invariant -> {state, data, error}
  let highlight = null; // interaction diagram selection
  let lastKey = null;
  const runs = new Map(); // key -> run (keep per model)
  const proofChecks = new Map(); // proof module -> {state, progress, error}
  // design visualization
  let D = null; // {design, mermaid} | {error}
  let wb = null; // whiteboard component (persistent per model)
  let wbHero = null; // hero section element (persistent per model)
  let player = null;
  let replayRun = null; // {trace, events, sequence, label}
  let tour = null; // {state, result, events, sequence, error}
  let mini = null;
  let refine = null; // {state, info, absDesign, error}
  let G = null; // GuaranteeReport json | {error}
  let checkAll = null; // {job, state, progress, completed, current, error}
  let lifecycle = { candidates: null, state: null, result: null, mermaid: null, error: null, expr: "" };
  const proofOverride = new Map(); // proof module -> ProofReport from a /api/proof run

  const key = () => `${app.spec}|${app.cfg || ""}`;

  // -- data loading -------------------------------------------------------------

  async function loadDesign({ quiet = false } = {}) {
    const k = key();
    if (!quiet) D = null;
    try {
      const data = await post("/api/design", app.specParams());
      if (k !== key()) return;
      D = data;
    } catch (e) {
      if (k !== key()) return;
      D = { error: e.message, status: e.status };
    }
    buildHero();
    if (S) render();
  }

  /** quiet: keep showing the current page while the new data loads (refresh after an edit on disk). */
  async function loadStatic({ quiet = false } = {}) {
    const k = key();
    loadDesign({ quiet });
    if (!quiet) {
      S = null;
      sErr = null;
      app.reviewStatic = null;
      render();
    }
    try {
      const data = await post("/api/review/static", app.specParams());
      if (k !== key()) return;
      // A stale answer is the previous analysis: the server is computing the new one.
      if (data.stale) {
        setTimeout(() => { if (k === key()) loadStatic({ quiet: true }); }, 2000);
        if (quiet && S) return;
      }
      if (quiet && S && !S.stale && data.token === S.token) return;
      sErr = null;
      S = data;
      app.reviewStatic = data;
      syncStepContext();
      app.emit("review-static");
      if ((data.refinements || []).length && app.cfg) loadRefinement();
      loadGuarantees();
    } catch (e) {
      if (k !== key()) return;
      sErr = e;
    }
    keepScroll(render);
  }

  /** Re-render without jumping: keep the review panel's scroll position. */
  function keepScroll(fn) {
    const top = panel.scrollTop;
    fn();
    panel.scrollTop = top;
  }

  function syncStepContext() {
    const docs = {};
    for (const n of Object.keys((S && S.actions) || {})) { const d = def(n); if (d && d.doc) docs[n] = d.doc; }
    setStepContext({
      actions: (S && S.actions) || {}, docs, ctx,
      onGoToCard: (name) => { const el = document.getElementById(domId("act", name)); if (el) scrollToEl(el); },
    });
  }

  async function loadGuarantees() {
    const k = key();
    if (!app.spec) return;
    try {
      const data = await post("/api/guarantees", app.specParams());
      if (k !== key()) return;
      G = data;
      const sums = app.modelSummaries || (app.modelSummaries = new Map());
      for (const cfg of G.models || []) {
        const sm = modelSummary(G, cfg);
        if (sm) sums.set(`${app.spec}|${cfg}`, sm);
      }
      app.renderTree();
    } catch (e) {
      if (k !== key()) return;
      G = { error: e.message, status: e.status };
    }
    rerenderGuarantees();
  }

  function rerenderGuarantees() {
    const old = document.getElementById("rv-sec-guarantees-wrap");
    if (old && S) old.replaceWith(guaranteesSection());
    else if (S) render();
  }

  function labelOf(cfg) {
    if (G && G.model_labels && G.model_labels[cfg]) return G.model_labels[cfg];
    return basename(cfg || "").replace(/\.cfg$/, "");
  }

  function guaranteesSection() {
    const wrap = h("div", { id: "rv-sec-guarantees-wrap" });
    if (!G) { wrap.append(h("div.loading-overlay", h("span.spinner"), "Collecting what is guaranteed…")); return wrap; }
    if (G.error) { wrap.append(h("p.muted.small", G.status === 501 ? "The guarantees summary is not available yet." : `Guarantees could not be computed: ${G.error}`)); return wrap; }
    wrap.append(guaranteesHero(G, {
      ctx, sevChip, labelOf,
      onHover: (vars) => { if (wb) wb.highlightVars(vars && vars.size ? vars : null); },
      sourceToggle: (name) => defSourceToggle(name),
      onJump: (kind, source) => {
        if (kind === "violation" && modelView()) { app.openSetup(app.spec, source, "wrong"); return; }
        const el = sections[kind === "proof" ? "proofs" : "wrong"]; if (el) scrollToEl(el);
      },
      canJump: (kind, e) => kind !== "violation" || modelView() || (e.source === app.cfg && canShowWrong()),
      mappingFor: (g) => { if (g.kind !== "refinement") return null; const r = claimRefinement(g.name) || refinementsNow().find((x) => (x.claim_definitions || []).includes(g.name)); const ms = r ? mappingSummary(r) : null; return ms ? { ...ms, onClick: () => { const el = sections.refine || document.getElementById("rv-sec-refine"); if (el) scrollToEl(el); } } : null; },
      onCheckSetups: (cfgs) => { if (!checkAll || checkAll.state !== "running") startCheckAll(cfgs); },
    }));
    if (app.notes && S && !S.induced) {
      for (const card of wrap.querySelectorAll("details.g-card")) {
        const name = card.id.replace(/^rv-g-/, "");
        const g = (G.guarantees || []).find((x) => String(x.name).replace(/[^\w-]/g, "_") === name);
        if (!g || g.kind === "refinement") continue;
        app.notes.decorate(card, "rule", g.name, { tools: card.querySelector(".g-title-row"), area: card.querySelector(".g-card-main") });
      }
      const groups = wrap.querySelector(".g-groups");
      if (groups) app.notes.groupReviewed(groups);
    }
    const ng = notGuaranteed(G, { ctx, sevChip });
    const mx = matrixBlock(G, {
      labelOf, checkAll,
      onCheckAll: () => startCheckAll(),
      onCancel: () => checkAll && post(`/api/jobs/${checkAll.job}/cancel`, {}).catch(() => {}),
      onCellClick: (cfg) => app.openSetup(app.spec, cfg),
    });
    if (ng || mx) wrap.append(h("div.g-below", ng, mx));
    return wrap;
  }

  async function startCheckAll(cfgs) {
    try {
      const { job } = await post("/api/check-all", { path: app.spec, timeout: 300, ...(Array.isArray(cfgs) ? { cfgs } : {}) });
      checkAll = { job, state: "running", completed: [], progress: "Starting…" };
      rerenderGuarantees();
      let seen = 0;
      const tick = async () => {
        const d = await get(`/api/jobs/${job}?since=999999999`);
        checkAll = { job, state: d.state, completed: d.completed || [], current: d.current, progress: (d.progress || []).slice(-1)[0], error: d.error };
        if ((d.completed || []).length !== seen || d.state !== "running") {
          seen = (d.completed || []).length;
          await loadGuarantees();
          loadSetups();
        } else rerenderGuarantees();
        if (d.state === "running") setTimeout(tick, 1000);
        else toast(d.state === "done" ? "All setups checked" : `Check all: ${d.state}`, d.state === "done" ? "ok" : "error", 3000);
      };
      tick();
    } catch (e) {
      toast(`Could not start: ${e.message}`, "error");
    }
  }

  async function ensureInduced() {
    if (refine && refine.info) return refine.info;
    const info = await post("/api/induced", app.specParams());
    refine = { ...(refine || {}), info };
    return info;
  }

  async function loadRefinement() {
    const k = key();
    refine = { state: "loading" };
    try {
      const info = await ensureInduced();
      if (k !== key()) return;
      const lk = app.refineLinks || (app.refineLinks = new Map());
      lk.set(k, [{ label: `Simple spec: ${info.abstract_module}`, info }]);
      app.renderTree();
      const d = await post("/api/design", { path: info.path, cfg: info.cfg });
      if (k !== key()) return;
      refine = { state: "done", info, absDesign: d.design };
    } catch (e) {
      if (k !== key()) return;
      refine = { ...(refine || {}), state: "error", error: e.message };
    }
    render();
  }

  async function openAbstract() {
    try {
      const info = await ensureInduced();
      app.inducedInfo = info;
      app.selectSpec(info.path, info.cfg, { view: "model" });
      app.setTab("review");
    } catch (e) {
      toast(`Cannot open the simple spec: ${e.message}`, "error", 8000);
    }
  }

  function refinementsNow() {
    const rep = report();
    const st = (S && S.refinements) || [];
    return st.map((r) => {
      const dyn = rep && (rep.refinements || []).find((x) => x.abstract_module === r.abstract_module);
      return dyn ? { ...r, ...dyn, abstract_doc: r.abstract_doc, abstract_rel: r.abstract_rel, mapping_mermaid: r.mapping_mermaid, mapping: r.mapping, abstract_variable_docs: r.abstract_variable_docs } : r;
    });
  }

  function refineSection() {
    const refs = refinementsNow();
    if (!refs.length) return null;
    const body = [];
    for (const ref of refs) {
      body.push(h("h3", `${ref.abstract_module} ↔ ${stem(app.spec)}`));
      if (refine && refine.state === "loading") body.push(h("div.loading-overlay", h("span.spinner"), "Preparing the simple spec…"));
      if (refine && refine.state === "error") body.push(h("p.warn-text.small", `The simple spec's own design could not be prepared: ${refine.error}`));
      const cs = currentSetup();
      body.push(sideBySide(ref, {
        absDesign: refine && refine.absDesign, ctx, mappingMermaid: ref.mapping_mermaid,
        setupConstants: cs ? cs.constants : null,
      }));
      if (modelView()) {
        const by = (ref.checked_by_cfg || []).map((c) => basename(c).replace(/\.cfg$/, ""));
        body.push(h("div.rv-block", h("h3", "Which steps do what in the simple spec"),
          h("p.muted", "This is counted per setup: open a setup that checks the claim", by.length ? ` (${by.join(", ")})` : "", " and run it to see which steps of this model perform which step of the simple spec.")));
      } else {
        const absActions = refine && refine.absDesign ? refine.absDesign.actions.map((a) => a.action) : [];
        body.push(correspondenceBlock(ref, { ctx, sevChip, abstractActions: absActions, correspondenceMermaid: ref.correspondence_mermaid, stepLink: (n) => stepLink(n) }));
      }
    }
    return section("refine", "Simple spec ↔ this model", "How each value of the simple spec is computed from this model's state, and which steps of this model perform which simple-spec step.", ...body);
  }

  async function loadModels() {
    try { models = await get("/api/models"); } catch { models = null; }
    app.emit("models", models);
    render();
  }

  async function startRun() {
    if (!app.spec) return;
    const editor = app.views.editor;
    if (editor && editor.dirtyPaths().size && confirm("You have unsaved edits. Save the active file first?")) await editor.saveActive();
    try {
      const { job } = await post("/api/review/run", app.specParams());
      run = { job, state: "running", progress: [], report: null, started: Date.now() };
      runs.set(key(), run);
      witnesses.clear();
      explainCache = new Map();
      startCache = null;
      render();
      poll();
    } catch (e) {
      toast(`Could not start the review: ${e.message}`, "error", 8000);
    }
  }

  async function cancelRun() {
    if (run && run.state === "running") {
      try { await post(`/api/jobs/${run.job}/cancel`, {}); } catch (e) { toast(e.message, "error"); }
    }
  }

  async function poll() {
    clearTimeout(pollTimer);
    const r = run;
    if (!r || r.state !== "running") return;
    try {
      const d = await get(`/api/jobs/${r.job}?since=999999999`);
      r.progress = d.progress || [];
      r.elapsed = d.elapsed;
      if (d.state !== "running") {
        r.state = d.state;
        r.report = d.result;
        r.story = d.story || null;
        r.events = d.events || null;
        r.stepLabels = d.step_labels || null;
        r.sequence = d.sequence || null;
        r.markdown = d.markdown;
        r.error = d.error;
        if (r === run && !r.quiet) toast(d.state === "done" ? "Review finished" : `Review ${d.state}: ${d.error || ""}`, d.state === "done" ? "ok" : "error", 3000);
        render();
        if (d.state === "done") autoExplain();
        if (r === run) { loadGuarantees(); loadSetups(); }
        return;
      }
      if (r === run) renderVerdictOnly();
    } catch (e) {
      r.state = "error";
      r.error = e.message;
      render();
      return;
    }
    pollTimer = setTimeout(poll, 500);
  }

  async function reattach() {
    const k = key();
    if (runs.has(k)) { run = runs.get(k); return; }
    run = null;
    try {
      const { jobs } = await get("/api/jobs");
      const mine = jobs.filter((j) => j.kind === "review" && j.params.path === app.spec && (j.params.cfg || "") === (app.cfg || ""));
      const last = mine[mine.length - 1];
      if (!last || k !== key() || runs.has(k)) return;
      run = { job: last.id, state: "running", progress: [], report: null, quiet: last.state !== "running" };
      runs.set(k, run);
      poll();
    } catch { /* ignore */ }
  }

  function witness(action) {
    const w = { state: "running" };
    witnesses.set(action, w);
    renderActionCard(action);
    post("/api/witness", { ...app.specParams(), action })
      .then(({ job }) => pollJob(job, (d) => {
        w.state = d.state;
        w.result = d.result;
        w.story = d.story;
        w.events = d.events;
        w.stepLabels = d.step_labels;
        w.sequence = d.sequence;
        w.error = d.error;
        renderActionCard(action);
      }))
      .catch((e) => { w.state = "error"; w.error = e.message; renderActionCard(action); });
  }

  function pollJob(job, done) {
    const tick = async () => {
      try {
        const d = await get(`/api/jobs/${job}?since=999999999`);
        if (d.state === "running") { setTimeout(tick, 500); return; }
        done(d);
      } catch (e) {
        done({ state: "error", error: e.message });
      }
    };
    tick();
  }

  function violatedState(report) {
    const tr = (report && report.tlc && report.tlc.trace) || [];
    for (let i = tr.length - 1; i >= 0; i--) if (tr[i].kind === "state" && Object.keys(tr[i].values || {}).length) return tr[i];
    return null;
  }

  async function autoExplain() {
    const rep = run && run.report;
    if (!rep || !rep.tlc || rep.tlc.status !== "invariant_violated" || !rep.tlc.violated) return;
    const inv = rep.tlc.violated;
    if (rep.violation_explanation && rep.violation_explanation.length) {
      explainCache.set(inv, { state: "done", data: rep.violation_explanation });
      renderSection("wrong");
      return;
    }
    const st = violatedState(rep);
    if (!st) return;
    explainCache.set(inv, { state: "running" });
    renderSection("wrong");
    try {
      const data = await post("/api/explain", { ...app.specParams(), invariant: inv, values: st.values });
      explainCache.set(inv, { state: "done", data });
    } catch (e) {
      explainCache.set(inv, { state: "error", error: e.message });
    }
    renderSection("wrong");
  }

  /** Labels of the other models (cfgs) of the same spec, for "check another model" hints. */
  function otherModels() {
    const ms = (models && models.models) || [];
    return ms.filter((m) => m.spec === app.spec && m.cfg !== app.cfg).map((m) => m.label);
  }

  function modelHint(what) {
    const others = otherModels().sort((a, b) => (a === "Default setup" ? -1 : b === "Default setup" ? 1 : 0));
    const list = others.length > 3 ? `${others.slice(0, 3).join(", ")}, …` : others.join(", ");
    return h("p.model-hint", "ⓘ This may be intentional: a model can deliberately leave out part of the system. ",
      others.length ? `Check another setup (${list}) to see ${what} exercised.` : `A different or larger setup would be needed to see ${what} exercised.`);
  }

  // -- helpers over the IR / static data ------------------------------------------------

  const ir = () => app.ir;
  function def(name) {
    const hit = app.definitionIndex().get(actionBase(name));
    return hit ? hit.def : null;
  }
  const modelView = () => app.reviewView === "model";
  const report = () => (!modelView() && run && run.state !== "running" ? run.report : null);
  // Rules of the whole model (every setup) on the model page; the setup's own list elsewhere.
  const ruleNames = () => (modelView() && S && S.model_invariant_names ? S.model_invariant_names : (S && S.invariant_names) || []);
  const propNames = () => (modelView() && S && S.model_property_names ? S.model_property_names : (S && S.property_names) || []);
  const findings = () => {
    const rep = report();
    const list = (rep && rep.findings) || (S && S.findings) || [];
    return [...list].sort((a, b) => (SEV_ORDER[a.severity] ?? 9) - (SEV_ORDER[b.severity] ?? 9));
  };
  const actionNames = () => Object.keys((S && S.actions) || {});
  // The model's own modules: the root module and the modules it EXTENDS (transitively). Modules it
  // only INSTANCEs (e.g. the simpler spec it refines into) are other systems: their variables and
  // rules are not part of this model.
  const ownModules = () => {
    const mods = (ir() && ir().modules) || {};
    const root = ir() && ir().root;
    const out = [];
    const seen = new Set();
    const todo = root ? [root] : [];
    while (todo.length) {
      const name = todo.pop();
      if (seen.has(name) || !mods[name]) continue;
      seen.add(name);
      out.push(mods[name]);
      for (const e of mods[name].extends || []) todo.push(e);
    }
    return out;
  };
  const varNames = () => {
    const own = ownModules().flatMap((m) => (m.variables || []).map((v) => v.name));
    const fromS = Object.keys((S && S.variables) || {});
    return [...new Set([...own, ...fromS])];
  };
  function modifies(action) {
    const vs = S && S.variables ? Object.values(S.variables) : [];
    if (vs.length && vs.some((v) => v.modified_by)) return vs.filter((v) => (v.modified_by || []).includes(action)).map((v) => v.name).sort();
    const a = S && S.actions && S.actions[action];
    const d = def(action);
    const set = new Set();
    if (a) for (const e of a.then || []) set.add(e.variable);
    if (d) for (const v of d.vars_primed || []) if (!(d.vars_unchanged || []).includes(v)) set.add(v);
    if (a) for (const v of a.unchanged || []) set.delete(v);
    return [...set].sort();
  }
  function reads(action) {
    const d = def(action);
    return d ? [...(d.vars_read || [])].sort() : [];
  }
  function couldBreak(inv) {
    const d = def(inv);
    if (!d) return [];
    const rd = new Set(d.vars_read || []);
    return actionNames().filter((a) => modifies(a).some((v) => rd.has(v)));
  }
  function coverage(action) {
    const rep = report();
    if (!rep || !rep.action_coverage) return undefined;
    const cov = rep.action_coverage;
    if (action in cov) return cov[action];
    const base = actionBase(action);
    return base in cov ? cov[base] : undefined;
  }

  // -- chips & popovers -----------------------------------------------------------------

  const ctx = {
    onRef(kind, name, chip) {
      openRef(kind, name, chip);
    },
  };

  function defSourceToggle(name) {
    const d = def(name);
    if (!d || !d.source) return null;
    const det = h("details.tla-toggle", h("summary", "Show TLA+"));
    let done = false;
    det.addEventListener("toggle", () => { if (det.open && !done) { done = true; det.append(highlightTla(d.source)); } });
    return det;
  }

  function goToCardButton(kind, name) {
    const el = document.getElementById(domId(kind, name));
    if (!el) return null;
    return h("button.btn.sm", { onclick: () => { document.querySelector(".popover .btn[aria-label=Close]")?.click(); scrollToEl(el); } }, "Go to its card ↓");
  }

  function openRef(kind, name, anchor) {
    if (kind === "var") {
      openPopover(anchor, `State variable “${name}”`, () => variableBody(name));
    } else if (kind === "const") {
      openPopover(anchor, `Model constant “${name}”`, () => constBody(name));
    } else if (kind === "action" || (S && S.actions && S.actions[name])) {
      openStepPopover(anchor, name);
    } else {
      openPopover(anchor, `“${name}”`, () => {
        const p = S && S.definitions ? S.definitions[name] : null;
        const d = def(name);
        return h(
          "div",
          d && d.doc ? h("p.doc", d.doc) : null,
          p ? renderProse(p, ctx) : h("p.muted", "No explanation available."),
          h("div.row", goToCardButton("inv", name), defSourceToggle(name)),
        );
      });
    }
  }

  function variableBody(name) {
    const v = S && S.variables ? S.variables[name] : null;
    if (!v) return h("p.muted", "No summary available.");
    return h(
      "div.kv",
      v.doc ? h("p.doc", v.doc) : null,
      v.type_prose ? [h("div.k", "Holds"), h("div.v", renderProse(v.type_prose, ctx))] : null,
      v.initial ? [h("div.k", "Starts as"), h("div.v", renderProse(v.initial, ctx))] : null,
      [h("div.k", "Changed by"), h("div.v", v.modified_by && v.modified_by.length ? v.modified_by.map((a) => refChip("action", a, ctx)) : h("span.muted", "no step (it never changes)"))],
      v.constrained_by && v.constrained_by.length ? [h("div.k", "Rules about it"), h("div.v", v.constrained_by.map((r) => refChip("def", r, ctx)))] : null,
      h("div.row", goToCardButton("var", name)),
    );
  }

  function constBody(name) {
    const model = ir() && ir().model;
    const val = model && model.constants ? model.constants[name] : undefined;
    const ov = model && model.overrides ? model.overrides[name] : undefined;
    let doc = null;
    if (ir()) for (const m of Object.values(ir().modules)) for (const c of m.constants || []) if (c.name === name && c.doc) doc = c.doc;
    return h(
      "div",
      doc ? h("p.doc", doc) : null,
      val !== undefined ? h("p", "In this model it is ", highlightTla(val, { inline: true }), ".") : null,
      ov !== undefined ? h("p", "In this model it is replaced by the definition ", refChip("def", ov, ctx), ".") : null,
      val === undefined && ov === undefined ? h("p.muted", "This constant is not given a value by the selected model.") : null,
    );
  }

  // -- sections ----------------------------------------------------------------------------

  const root = h("div.review");
  panel.append(root);
  const sections = {};

  function section(id, title, subtitle, ...body) {
    const el = h("section.rv-section", { id: `rv-sec-${id}`, "aria-labelledby": `rv-h-${id}` },
      h("h2", { id: `rv-h-${id}` }, title), subtitle ? h("p.rv-sub", subtitle) : null, ...body);
    sections[id] = el;
    return el;
  }

  let SD = null; // /api/setups payload for this model
  async function loadSetups() {
    const k = key();
    try {
      const d = await post("/api/setups", { path: app.spec });
      if (k !== key()) return;
      SD = d;
    } catch (e) {
      if (k !== key()) return;
      SD = { error: e.message, status: e.status };
    }
    if (S) render();
  }

  function currentSetup() {
    return SD && SD.setups ? SD.setups.find((x) => x.cfg === app.cfg) : null;
  }

  function setupLabel() {
    const st = currentSetup();
    if (st) return st.label;
    return app.cfg ? basename(app.cfg).replace(/\.cfg$/, "") : "(none)";
  }

  function setupSizes() {
    const st = currentSetup();
    if (!st) {
      const m = models && models.models ? models.models.find((x) => x.spec === app.spec && x.cfg === app.cfg) : null;
      return m && m.setup ? m.setup.sizes : "";
    }
    return st.constants.filter((c) => !String(c.value).startsWith("<-") && (c.count !== null || /^-?\d+$/.test(c.value))).map((c) => `${c.name} ${c.count !== null ? String(c.value).replace(/^\{|\}$/g, "").trim() || "none" : c.value}`).join(" · ");
  }

  function setupsSection() {
    if (!SD || SD.error || !(SD.setups || []).length) return null;
    const list = SD.setups;
    const consts = [];
    for (const st of list) for (const c of st.constants) if (!consts.includes(c.name)) consts.push(c.name);
    const differing = new Set(list.flatMap((st) => st.constants.filter((c) => c.differs).map((c) => c.name)));
    const shown = consts.filter((n) => differing.has(n)).concat(consts.filter((n) => !differing.has(n)));
    const unionInv = [...new Set(list.flatMap((st) => st.invariants))];
    const RES = { ok: ["ok", "No rule broken"], broken: ["error", "Broken"], partial: ["warning", "Not finished"] };
    const table = h("table.setups-table",
      h("thead", h("tr", h("th", "Setup"), shown.map((n) => h("th", { class: differing.has(n) ? "differs" : "" }, n)),
        h("th", "Explores"), h("th", "Stuck-state check"), h("th", "Rules checked"), h("th", "Last result"))),
      h("tbody", list.map((st) => {
        const cmap = new Map(st.constants.map((c) => [c.name, c]));
        const res = st.last_result ? RES[st.last_result.verdict] || RES.partial : null;
        return h("tr", { class: !modelView() && st.cfg === app.cfg ? "current" : "", onclick: () => app.openSetup(app.spec, st.cfg), title: `Open setup ${st.label}${st.note ? `\nAuthor's note (not verified): ${st.note}` : ""}` },
          h("td.setup-name", h("strong", st.label), h("div.small.faint", basename(st.cfg))),
          shown.map((n) => { const c = cmap.get(n); return h("td", { class: c && c.differs ? "differs" : "" }, c ? (String(c.value).startsWith("<-") ? h("span.faint", c.phrase) : c.count !== null ? String(c.value).replace(/^\{|\}$/g, "").trim() || "none" : c.value) : h("span.faint", "—")); }),
          h("td", st.behavior, st.fairness ? h("span.setup-badge", " fairness") : null),
          h("td", st.deadlock_checked ? "yes" : h("span.warn-text", "no")),
          h("td", { title: `checked: ${st.invariants.join(", ") || "none"}${st.properties.length ? `\neventually: ${st.properties.join(", ")}` : ""}` }, `${st.invariants.length}/${unionInv.length}`, st.properties.length ? h("span.small.faint", ` +${st.properties.length} eventually`) : null),
          h("td", res ? sevChip(res[0], res[1]) : h("span.status-pending", "not run"), st.last_result && st.last_result.states != null ? h("div.small.faint", `${fmtInt(st.last_result.states)} states`) : null));
      })));
    const diffs = h("div.setup-diffs", list.map((st) => h("details.setup-diff", { open: false },
      h("summary", h("strong", st.label), st.note ? h("span.small.muted", [" — ", h("span.author-tag", "author's note: "), st.note.length > 140 ? st.note.slice(0, 137) + "…" : st.note]) : null),
      h("ul", (st.differences || []).map((d) => h("li", d))))));
    const running = checkAll && checkAll.state === "running";
    const tools = h("div.row.setups-tools",
      running ? h("span.small.muted", checkAll.progress || "Checking…") : null, h("span.grow"),
      running ? h("button.btn.sm", { onclick: () => post(`/api/jobs/${checkAll.job}/cancel`, {}).catch(() => {}) }, "Cancel")
        : h("button.btn.sm.primary", { onclick: () => startCheckAll(), title: "Run the model checker on every setup of this model (each with a time limit)" }, "▶ Check all setups"));
    return section("setups", "Setups of this model", "Each setup is one .cfg file: the same model checked with different sizes and rules. Results only hold for the sizes of the setup that produced them. Click a row to open that setup: its parameters and its result.",
      tools, h("div.setups-scroll", table), diffs);
  }

  function header() {
    const modDoc = app.rootModule && app.rootModule.doc ? app.rootModule.doc.split(/\n\s*\n/)[0] : null;
    if (modelView()) {
      const n = SD && SD.setups ? SD.setups.length : null;
      return h("header.rv-header",
        h("div.rv-kicker", "Model review"),
        h("h1", h("span.rv-word", "Model "), stem(app.spec)),
        modDoc ? h("p.rv-desc.muted", cut(modDoc.replace(/\s+/g, " "), 300)) : null,
        h("div.rv-meta",
          h("span", "Spec ", h("code", basename(app.spec))),
          n != null ? h("span", `${n} setup${n === 1 ? "" : "s"} — everything about the model is reviewed here; each setup has a short page with its parameters and result`) : null,
          h("button.linklike", { onclick: (ev) => openGlossary(ev.currentTarget) }, "What do these words mean?")));
    }
    const st = currentSetup();
    const m = models && models.models ? models.models.find((x) => x.spec === app.spec && (x.cfg || "") === (app.cfg || "")) : null;
    const label = st ? st.label : m ? m.label : basename(app.cfg || "").replace(/\.cfg$/, "");
    const head = h("header.rv-header",
      h("button.linklike.rv-back", { onclick: () => app.openModel(app.spec) }, `← Back to the model review (${stem(app.spec)})`),
      h("div.rv-kicker", "Setup"),
      h("h1", h("span.rv-word", "Setup "), label, h("span.rv-model", " of model ", stem(app.spec)), h("span.rv-cfg", ` (${basename(app.cfg || "")})`)),
      h("div.rv-meta",
        app.cfg ? h("span", "Setup file ", h("code", basename(app.cfg))) : h("span.warn-text", "No setup (.cfg) selected — the model checker cannot run"),
        h("button.linklike", { onclick: (ev) => openGlossary(ev.currentTarget) }, "What do these words mean?")),
      h("div.rv-head-tools"));
    if (app.notes && app.cfg && S && !S.induced) app.notes.decorate(head, "setup", app.cfg, { tools: head.querySelector(".rv-head-tools") });
    return head;
  }

  // Setup page ------------------------------------------------------------------------------

  function cardLink(kind, name) {
    return h("button.linklike", { title: `Open the card of ${name} on the model review`, onclick: () => { app.pendingAnchor = domId(kind, name); app.openModel(app.spec); } }, name);
  }

  function parametersSection() {
    const st = currentSetup();
    if (!st) return section("params", "Parameters of this setup", null, h("div.loading-overlay", h("span.spinner"), "Reading the setup…"));
    const rows = st.constants.map((c) => h("tr", { class: c.differs ? "differs" : "" },
      h("td.var", h("span.vname", c.name)),
      h("td.mono", c.value),
      h("td", c.phrase && c.phrase !== c.value ? c.phrase : "", c.differs ? h("span.setup-badge.differs-tag", " differs from other setups") : null)));
    const table = h("table.vtable.params-table", h("thead", h("tr", h("th", "Constant"), h("th", "Value in this setup"), h("th", "Meaning"))), h("tbody", rows));
    return section("params", "Parameters of this setup", "What this setup decides: the sizes, the replaced definitions and how the model is explored. Highlighted rows differ from the model's other setups.",
      st.note ? h("p.rv-desc", h("span.author-tag", "author's note (unverified): "), st.note) : null,
      h("ul.params-facts",
        h("li", "Explores ", h("code", st.behavior || "Spec"), st.fairness ? " — with fairness assumptions (steps that stay possible eventually happen)" : ""),
        h("li", st.deadlock_checked ? "Reports stuck states (where no step is possible)" : h("span.warn-text", "Does not report stuck states (deadlock check off)")),
        (st.constraints || []).length ? h("li", "Limits exploration with: ", st.constraints.map((c, i) => [i ? ", " : "", h("code", c)])) : null),
      h("div.setups-scroll", table),
      (st.differences || []).length ? h("details.setup-diff", h("summary", "How it differs from the other setups"), h("ul", st.differences.map((d) => h("li", d)))) : null);
  }

  function checksSection() {
    const st = currentSetup();
    const invs = st ? st.invariants : ((S && S.invariant_names) || []);
    const props = st ? st.properties : ((S && S.property_names) || []);
    const norm = (t) => String(t || "").toLowerCase().replace(/[^a-z0-9]/g, "");
    const head = (n) => {
      const hl = S && S.headlines && S.headlines[n];
      const dt = S && S.doc_titles && S.doc_titles[n];
      if (hl && norm(hl) !== norm(n)) return h("span.muted", " — ", renderInlineMarkup(hl, ctx));
      return dt ? h("span.muted", " — ", dt, h("span.small.faint", " (author's description)")) : null;
    };
    const allInv = (S && S.model_invariant_names) || invs;
    const allProp = (S && S.model_property_names) || props;
    const notChecked = [...allInv.filter((n) => !invs.includes(n)), ...allProp.filter((n) => !props.includes(n))];
    return section("checks", "What this setup checks", "Rules are reviewed once, on the model review page; click a name to open its card there.",
      invs.length ? h("ul.checks-list", invs.map((n) => h("li", cardLink("inv", n), head(n)))) : h("p.warn-text", "This setup checks no rule that must always hold."),
      props.length ? [h("h3", "Things that must eventually happen"), h("ul.checks-list", props.map((n) => h("li", cardLink("prop", n), head(n))))] : null,
      notChecked.length ? h("p.small", h("strong", "Not checked in this setup: "), notChecked.map((n, i) => [i ? ", " : "", cardLink(allInv.includes(n) ? "inv" : "prop", n)])) : null);
  }

  function setupFindingsSection() {
    const rep = report();
    if (!rep) return null;
    const body = [];
    const never = actionNames().filter((a) => coverage(a) === 0);
    if (never.length) body.push(h("div.rv-block", h("h3", "Steps that never happen in this setup"), h("p.small", never.map((a, i) => [i ? ", " : "", stepLink(a)])), modelHint("these steps")));
    const vac = (rep.vacuity || []).filter((v, i, all) => v.reachable === false && all.findIndex((x) => x.invariant === v.invariant) === i);
    if (vac.length) body.push(h("div.rv-block", h("h3", "Rules that are never really tested here"), h("ul.gaps", vac.map((v) => h("li", sevChip("warning", "Vacuous"), " ", cardLink("inv", v.invariant), ": its “if” part never happens in this setup.")))));
    for (const ref of refinementsNow().filter((r) => (rep.refinements || []).some((x) => x.abstract_module === r.abstract_module))) {
      const absActions = refine && refine.absDesign ? refine.absDesign.actions.map((a) => a.action) : [];
      body.push(correspondenceBlock(ref, { ctx, sevChip, abstractActions: absActions, correspondenceMermaid: ref.correspondence_mermaid, stepLink: (n) => stepLink(n) }));
    }
    const mut = pv().mutationsSection(rep.mutations);
    if (mut) body.push(mut);
    return body.length ? section("setup-findings", "Also found in this setup", null, ...body) : null;
  }

  function renderSetupPage() {
    if (S.errors && Object.keys(S.errors).length) {
      root.append(h("details.rv-errors", h("summary", `Some parts of the review are unavailable (${Object.keys(S.errors).join(", ")})`), h("pre.log", Object.entries(S.errors).map(([k, v]) => `${k}: ${v}`).join("\n"))));
    }
    root.append(parametersSection(), checksSection());
    verdict();
    root.append(section("result", "Result of this setup", null, verdictBox));
    for (const s of [wrongSection(), setupFindingsSection()].filter(Boolean)) root.append(s);
    applyPending();
  }

  function applyPending() {
    if (app.pendingSection && sections[app.pendingSection]) {
      // Re-applied by every render for a moment: data for a newly selected model arrives in several renders.
      const target = sections[app.pendingSection];
      requestAnimationFrame(() => target.scrollIntoView({ block: "start" }));
      if (!app.pendingTimer) app.pendingTimer = setTimeout(() => { app.pendingSection = null; app.pendingTimer = null; }, 2000);
    }
    if (app.pendingAnchor) {
      const el = root.querySelector(`#${CSS.escape(app.pendingAnchor)}`);
      if (el) {
        const grp = el.closest("details.n-reviewed-group");
        if (grp) grp.open = true;
        requestAnimationFrame(() => { el.scrollIntoView({ block: "center" }); el.classList.add("n-flash"); setTimeout(() => el.classList.remove("n-flash"), 1600); });
        if (!app.anchorTimer) app.anchorTimer = setTimeout(() => { app.pendingAnchor = null; app.anchorTimer = null; }, 1500);
      }
    }
  }

  // Verdict -------------------------------------------------------------------------------

  const verdictBox = h("div.verdict-wrap");

  function verdict() {
    clear(verdictBox);
    const fs = findings();
    const rep = report();
    const problems = fs.filter((f) => f.severity === "error" || f.severity === "warning");
    let cls, icon, title, sub;
    const actionsEl = h("div.verdict-actions");
    if (run && run.state === "running") {
      cls = "running";
      icon = h("span.spinner.big");
      title = "Reviewing…";
      const last = run.progress[run.progress.length - 1];
      sub = `${last || "Starting the model checker…"}${run.elapsed ? ` (${fmtDuration(run.elapsed)} so far)` : ""}`;
      actionsEl.append(h("button.btn", { onclick: cancelRun }, "Cancel"));
    } else if (!rep) {
      cls = "pending";
      icon = h("span.verdict-icon", "?");
      title = run && run.state === "error" ? "The review could not finish" : `Not checked yet in setup ${setupLabel()}`;
      sub = run && run.state === "error"
        ? run.error
        : `Reading the spec found ${problems.length ? `${problems.length} thing${problems.length === 1 ? "" : "s"} worth a look` : "nothing suspicious so far"}. Run the review to let the model checker try every reachable state.`;
      actionsEl.append(h("button.btn.primary.lg", { onclick: startRun, disabled: !app.spec || !app.cfg, title: app.cfg ? "Run the model checker and all review checks" : "Select a setup (.cfg) first" }, "▶ Run review"));
    } else {
      const errors = fs.filter((f) => f.severity === "error").length;
      const tlc = rep.tlc || {};
      const finished = ["ok", "invariant_violated", "property_violated", "deadlock", "assumption_failed"].includes(tlc.status) && run.state !== "cancelled";
      if (!finished) {
        cls = errors ? "bad" : "pending";
        icon = h("span.verdict-icon", errors ? "✖" : "…");
        title = tlc.status === "cancelled" || run.state === "cancelled" ? "Review stopped before it finished" : "The model checker could not finish";
        if (errors) title += ` — ${errors} problem${errors === 1 ? "" : "s"} found so far`;
      } else if (errors) {
        // (the setup is named in the subtitle below)
        cls = "bad";
        icon = h("span.verdict-icon", "✖");
        title = `${errors} problem${errors === 1 ? "" : "s"} found${problems.length > errors ? `, plus ${problems.length - errors} thing${problems.length - errors === 1 ? "" : "s"} to check` : ""}`;
      } else if (problems.length) {
        cls = "warn";
        icon = h("span.verdict-icon", "!");
        title = `No rule was broken — ${problems.length} thing${problems.length === 1 ? "" : "s"} worth a closer look`;
      } else {
        cls = "good";
        icon = h("span.verdict-icon", "✓");
        title = "No problems found";
      }
      const st = tlc.stats || {};
      if (cls === "warn" || cls === "good") title = title.replace(/^No rule was broken/, `No rule was broken in setup ${setupLabel()}`).replace(/^No problems found$/, `No problems found in setup ${setupLabel()}`);
      else if (cls === "bad") title += ` in setup ${setupLabel()}`;
      sub = [
        setupSizes() ? `Setup ${setupLabel()} (sizes: ${setupSizes()}).` : `Setup ${setupLabel()}.`,
        !finished ? "Results below are incomplete: rules were only checked on the states explored before it stopped." : "",
        tlc.status === "ok" ? `The model checker explored every reachable state${st.distinct != null ? ` (${fmtInt(st.distinct)} states)` : ""} and every rule held.` : tlc.summary || "",
        run.elapsed ? `Took ${fmtDuration(run.elapsed)}.` : "",
      ].filter(Boolean).join(" ");
      actionsEl.append(h("button.btn", { onclick: startRun }, "↻ Run again"));
    }
    // Collapse runs of live counters ("… 1,234 states …") into their latest message.
    const steps = [];
    for (const m of (run && run.progress) || []) {
      const k = String(m).split(/\d/)[0];
      if (steps.length && /\d/.test(m) && String(steps[steps.length - 1]).split(/\d/)[0] === k) steps[steps.length - 1] = m;
      else steps.push(m);
    }
    const progress = run && steps.length
      ? h("details.rv-progress", { open: run.state === "running" }, h("summary", run.state === "running" ? "Progress" : "What the review did"),
        h("ol", steps.map((p, i) => h("li", { class: run.state === "running" && i === steps.length - 1 ? "current" : "done" }, p))))
      : null;
    verdictBox.append(
      h("div.verdict", { class: cls, role: "status" }, h("div.verdict-main", icon, h("div.grow", h("div.verdict-title", title), h("div.verdict-sub", sub)), actionsEl), progress, checklist(fs)),
    );
  }

  function trustExtra() {
    const q = refinementTrustQuestion(refinementsNow(), { report: report(), cfg: app.cfg, propertyNames: (S && S.property_names) || [] });
    return q ? [q] : [];
  }

  function renderVerdictOnly() {
    verdict();
    const old = document.getElementById("rv-sec-trust");
    if (old) old.replaceWith(pv().trustPanel(report(), !!(run && run.state === "running"), trustExtra()));
  }

  function subjectTarget(f) {
    for (const s of f.subjects || []) {
      for (const kind of ["inv", "act", "var", "prop"]) {
        const el = document.getElementById(domId(kind, s));
        if (el) return el;
      }
    }
    if (f.category === "invariants") return sections.rules;
    if (f.category === "actions") return sections.happen;
    if (f.category === "liveness") return sections.rules;
    return sections.gaps;
  }

  function checklist(fs) {
    if (!fs.length) return null;
    const main = fs.filter((f) => f.severity === "error" || f.severity === "warning");
    const notes = fs.filter((f) => !(f.severity === "error" || f.severity === "warning"));
    const wrap = h("div.checklist-wrap");
    if (main.length) wrap.append(h("div.checklist-head", "Needs your attention"), findingList(main));
    if (notes.length) {
      const det = h("details.notes", { open: !main.length }, h("summary.checklist-head", `${notes.length} note${notes.length === 1 ? "" : "s"} and passed check${notes.length === 1 ? "" : "s"}`), findingList(notes));
      wrap.append(det);
    }
    return wrap;
  }

  function findingList(fs) {
    const ul = h("ul.checklist");
    for (const f of fs) {
      const det = h("details.check-item", { class: (SEV[f.severity] || SEV.info).cls, "data-fid": f.id },
        h("summary", h("span.sev-dot", { "aria-label": (SEV[f.severity] || SEV.info).label }, (SEV[f.severity] || SEV.info).icon), h("span.ck-title", f.title),
          h("button.btn.sm.ghost.ck-go", { title: "Show the related card", onclick: (ev) => { ev.preventDefault(); const t = subjectTarget(f); if (t) scrollToEl(t); } }, "Show ↓")),
        f.detail ? h("div.ck-detail", renderInlineMarkup(f.detail, ctx)) : null);
      ul.append(h("li", det));
    }
    return ul;
  }

  // What this model describes ------------------------------------------------------------------

  function describeSection() {
    const body = [];
    const scope = (report() && report().scope && report().scope.length ? report().scope : S.scope) || [];
    if (scope.length) {
      body.push(h("div.rv-block", h("h3", "The setup being checked"), h("p.rv-hint", "Model checking only covers this small, concrete setup — not every possible size."),
        h("ul.scope", scope.map((p) => h("li", renderProse(p, ctx))))));
    }
    const vars = varNames();
    if (vars.length) {
      const grid = h("div.card-grid");
      for (const v of vars) grid.append(variableCard(v));
      body.push(h("div.rv-block", h("h3", "What the system remembers (state)"), h("p.rv-hint", `${vars.length} variable${vars.length === 1 ? "" : "s"}. Together they make up one “state”.`), grid));
    }
    if (actionNames().length && vars.length) body.push(h("div.rv-block", h("h3", "Who changes what"), h("p.rv-hint", "Which steps change (or only read) which pieces of state. Click a step or a variable to see just its connections."), interactionDiagram()));
    const sms = (ir() && ir().state_machines) || [];
    for (const sm of sms) body.push(stateMachineBlock(sm));
    if (app.cfg) body.push(lifecycleBlock());
    return section("describe", "What this model describes", "Check that this matches the design you had in mind.", ...body);
  }

  function variableCard(name) {
    const v = (S.variables || {})[name] || {};
    const nameRow = h("div.vcard-name", h("code", name), h("span.grow"));
    const card = h(
      "article.vcard",
      { id: domId("var", name) },
      nameRow,
      v.doc ? h("p.doc", v.doc) : null,
      v.type_prose ? h("div.vline", h("span.vlabel", "Holds"), renderProse(v.type_prose, ctx)) : null,
      v.initial ? h("div.vline", h("span.vlabel", "Starts as"), renderProse(v.initial, ctx)) : null,
      h("div.vline", h("span.vlabel", "Changed by"),
        v.modified_by && v.modified_by.length ? h("span.chips", v.modified_by.map((a) => refChip("action", a, ctx))) : h("span.muted", "nothing — it never changes")),
    );
    if (app.notes && S && !S.induced) app.notes.decorate(card, "variable", name, { tools: nameRow });
    return card;
  }

  // "Who changes what": a step × variable matrix (default when big) and a line view that is focused
  // on one step / variable (default only for small specs). Grouping by participant comes from the
  // design model (D.design) when it is loaded; ordering is deterministic.
  function interactionDiagram() {
    const acts = actionNames();
    const vars = varNames();
    const big = acts.length * vars.length > 150;
    const root = h("div.ia");
    let mode = big ? { view: "matrix" } : { view: "lines", focus: null };
    const mods = new Map(acts.map((a) => [a, new Set(modifies(a))]));
    const rds = new Map(acts.map((a) => [a, new Set(reads(a).filter((v) => !mods.get(a).has(v)))]));
    const go = (m) => { mode = m; highlight = m.focus || null; render(); };

    function grouping() {
      const design = D && D.design ? D.design : null;
      const actorOrder = design ? design.actors.map((a) => a.name) : [];
      const actorOf = new Map(design ? design.actions.map((r) => [r.action, r.actor && actorOrder.includes(r.actor) ? r.actor : null]) : []);
      const ownerOf = new Map(design ? design.state.map((p) => [p.variable, p.owner && actorOrder.includes(p.owner) ? p.owner : null]) : []);
      const rank = (g) => (g === null ? actorOrder.length : actorOrder.indexOf(g));
      const vIdx = new Map(vars.map((v, i) => [v, i]));
      const vOrder = [...vars].sort((x, y) => rank(ownerOf.get(x) ?? null) - rank(ownerOf.get(y) ?? null) || vIdx.get(x) - vIdx.get(y));
      const col = new Map(vOrder.map((v, i) => [v, i]));
      const sig = (a) => [...mods.get(a)].map((v) => col.get(v)).filter((i) => i !== undefined).sort((p, q) => p - q);
      const cmpSig = (p, q) => { for (let i = 0; i < Math.min(p.length, q.length); i++) if (p[i] !== q[i]) return p[i] - q[i]; return p.length - q.length; };
      const aIdx = new Map(acts.map((a, i) => [a, i]));
      const aOrder = [...acts].sort((x, y) => rank(actorOf.get(x) ?? null) - rank(actorOf.get(y) ?? null) || cmpSig(sig(x), sig(y)) || aIdx.get(x) - aIdx.get(y));
      return { vOrder, aOrder, grouped: actorOrder.length > 0,
        vGroup: (v) => ownerOf.get(v) ?? null, aGroup: (a) => actorOf.get(a) ?? null };
    }

    function matrixView() {
      const { vOrder, aOrder, vGroup, aGroup, grouped } = grouping();
      const table = h("table.iam", { role: "grid", "aria-label": "Which steps change which variables" });
      const thead = h("thead");
      if (grouped) {
        const tr = h("tr.iam-groups", h("th.iam-corner"));
        let i = 0;
        while (i < vOrder.length) {
          const g = vGroup(vOrder[i]);
          let n = 0;
          while (i + n < vOrder.length && vGroup(vOrder[i + n]) === g) n++;
          tr.append(h("th.iam-group", { colSpan: n }, g ? `state of ${g}` : "shared state"));
          i += n;
        }
        thead.append(tr);
      }
      const hr = h("tr", h("th.iam-corner", h("span.muted.small", "step ╲ variable")));
      vOrder.forEach((v, j) => hr.append(h("th.iam-col", { "data-col": j, scope: "col" },
        h("button.iam-vname", { type: "button", title: `Show only what touches ${v}`, onclick: () => go({ view: "lines", focus: { kind: "var", name: v }, from: "matrix" }) }, v))));
      thead.append(hr);
      const tbody = h("tbody");
      let lastG;
      for (const a of aOrder) {
        const g = aGroup(a);
        if (grouped && g !== lastG) tbody.append(h("tr.iam-rowgroup", h("th", { colSpan: vOrder.length + 1, scope: "rowgroup" }, g ? `steps of ${g}` : "steps not tied to one participant")));
        lastG = g;
        const tr = h("tr", h("th.iam-row", { scope: "row" },
          h("button.iam-aname", { type: "button", title: `Show only what ${a} touches`, onclick: () => go({ view: "lines", focus: { kind: "act", name: a }, from: "matrix" }) }, a)));
        vOrder.forEach((v, j) => {
          const w = mods.get(a).has(v), r = rds.get(a).has(v);
          tr.append(h("td.iam-cell", { "data-col": j, class: w ? "w" : r ? "r" : "", title: w ? `${a} changes ${v}` : r ? `${a} only reads ${v}` : "" }, w ? "●" : r ? "○" : ""));
        });
        tbody.append(tr);
      }
      table.append(thead, tbody);
      // row / column hover highlight
      let hot = null;
      table.addEventListener("mouseover", (ev) => {
        const cell = ev.target.closest("td.iam-cell, th.iam-col");
        const col = cell ? cell.dataset.col : null;
        if (col === hot) return;
        if (hot !== null) for (const c of table.querySelectorAll(`[data-col="${hot}"]`)) c.classList.remove("hot");
        hot = col;
        if (col !== null) for (const c of table.querySelectorAll(`[data-col="${col}"]`)) c.classList.add("hot");
      });
      table.addEventListener("mouseleave", () => { if (hot !== null) for (const c of table.querySelectorAll(`[data-col="${hot}"]`)) c.classList.remove("hot"); hot = null; });
      table.addEventListener("click", (ev) => {
        const cell = ev.target.closest("td.iam-cell");
        if (cell && cell.textContent) go({ view: "lines", focus: { kind: "act", name: cell.parentElement.querySelector(".iam-aname").textContent }, from: "matrix" });
      });
      return h("div",
        h("div.iam-bar", h("span.iam-legend", h("b", "●"), " changes · ", h("b", "○"), " only reads · empty = untouched"),
          h("span.muted.small", `${acts.length} steps × ${vars.length} variables. Click a step or a variable to see only its connections.`),
          !big ? h("button.btn.sm", { onclick: () => go({ view: "lines", focus: null }) }, "Show as lines") : null),
        h("div.iam-scroll", table));
    }

    function lineView(focus) {
      let la = acts, lv = vars;
      if (focus && focus.kind === "act") { la = [focus.name]; lv = vars.filter((v) => mods.get(focus.name).has(v) || rds.get(focus.name).has(v)); }
      if (focus && focus.kind === "var") { lv = [focus.name]; la = acts.filter((a) => mods.get(a).has(focus.name) || rds.get(a).has(focus.name)); }
      const rowH = 34, pad = 14;
      const leftW = Math.max(120, Math.min(260, Math.max(0, ...la.map((a) => a.length)) * 8 + 28));
      const rightW = Math.max(100, Math.min(240, Math.max(0, ...lv.map((v) => v.length)) * 8 + 28));
      const gapW = 260;
      const W = leftW + gapW + rightW + pad * 2;
      const H = Math.max(1, la.length, lv.length) * rowH + pad * 2;
      const ay = (i) => pad + (H - pad * 2 - la.length * rowH) / 2 + i * rowH + rowH / 2;
      const vy = (i) => pad + (H - pad * 2 - lv.length * rowH) / 2 + i * rowH + rowH / 2;
      const NS = "http://www.w3.org/2000/svg";
      const s = (tag, attrs, ...kids) => { const e = document.createElementNS(NS, tag); for (const [k, v] of Object.entries(attrs || {})) e.setAttribute(k, v); kids.forEach((k) => k && e.append(k)); return e; };
      const svg = s("svg", { viewBox: `0 0 ${W} ${H}`, class: "ia-svg", role: "img", "aria-label": "Which steps change which variables" });
      svg.style.maxWidth = `${Math.round(W * 1.1)}px`;
      const edges = [];
      la.forEach((a, i) => {
        for (const [v, kind] of [...[...mods.get(a)].map((v) => [v, "w"]), ...[...rds.get(a)].map((v) => [v, "r"])]) {
          const j = lv.indexOf(v);
          if (j < 0) continue;
          const x1 = pad + leftW, y1 = ay(i), x2 = pad + leftW + gapW, y2 = vy(j);
          const p = s("path", { d: `M${x1},${y1} C${x1 + gapW / 2},${y1} ${x2 - gapW / 2},${y2} ${x2},${y2}`, class: `ia-edge ${kind === "w" ? "write" : "read"}` });
          p.dataset.a = a;
          p.dataset.v = v;
          edges.push(p);
          svg.append(p);
        }
      });
      const nodes = [];
      const node = (x, y, w, label, kind, name) => {
        const g = s("g", { class: `ia-node ${kind}`, tabindex: "0", role: "button", "aria-label": `${kind === "act" ? "Step" : "Variable"} ${name}` });
        g.append(s("rect", { x, y: y - 13, width: w, height: 26, rx: 13 }), s("text", { x: x + w / 2, y: y + 4, "text-anchor": "middle" }, document.createTextNode(label)));
        g.dataset.kind = kind;
        g.dataset.name = name;
        // focused view: clicking another item re-focuses on it; full view: toggle highlight
        const pick = () => {
          if (focus) { if (!(focus.kind === kind && focus.name === name)) go({ view: "lines", focus: { kind, name }, from: mode.from }); return; }
          highlight = highlight && highlight.kind === kind && highlight.name === name ? null : { kind, name };
          applyIa();
        };
        g.addEventListener("click", pick);
        g.addEventListener("keydown", (ev) => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); pick(); } });
        nodes.push(g);
        svg.append(g);
      };
      la.forEach((a, i) => node(pad, ay(i), leftW, cut(a, 30), "act", a));
      lv.forEach((v, i) => node(pad + leftW + gapW, vy(i), rightW, cut(v, 28), "var", v));
      const caption = h("div.ia-caption", "Click a step or a variable.");
      function applyIa() {
        const hl = highlight;
        const linked = new Set();
        for (const e of edges) {
          const on = hl && ((hl.kind === "act" && e.dataset.a === hl.name) || (hl.kind === "var" && e.dataset.v === hl.name));
          e.classList.toggle("on", !!on);
          e.classList.toggle("dim", !!hl && !on);
          if (on) { linked.add("act:" + e.dataset.a); linked.add("var:" + e.dataset.v); }
        }
        for (const n of nodes) {
          const id = `${n.dataset.kind}:${n.dataset.name}`;
          n.classList.toggle("sel", !!hl && hl.kind === n.dataset.kind && hl.name === n.dataset.name);
          n.classList.toggle("dim", !!hl && !linked.has(id) && !(hl.kind === n.dataset.kind && hl.name === n.dataset.name));
        }
        clear(caption);
        if (!hl) caption.append("Click a step or a variable.");
        else if (hl.kind === "act") {
          const m = [...mods.get(hl.name)].sort(), r = [...rds.get(hl.name)].sort();
          append(caption, [refChip("action", hl.name, ctx), m.length ? [" can change ", ...joinChips(m.map((v) => refChip("var", v, ctx)))] : " changes nothing", r.length ? [" and looks at ", ...joinChips(r.map((v) => refChip("var", v, ctx)))] : "", "."]);
        } else {
          const w = acts.filter((a) => mods.get(a).has(hl.name));
          const r = acts.filter((a) => rds.get(a).has(hl.name));
          append(caption, [refChip("var", hl.name, ctx), w.length ? [" is changed by ", ...joinChips(w.map((a) => refChip("action", a, ctx)))] : " is never changed", r.length ? [" and read by ", ...joinChips(r.map((a) => refChip("action", a, ctx)))] : "", "."]);
        }
      }
      setTimeout(applyIa);
      const bar = h("div.iam-bar",
        h("span.iam-legend", h("span.iam-line.w"), " changes · ", h("span.iam-line.r"), " only reads"),
        focus ? h("span.small", `Only the connections of ${focus.kind === "act" ? "step" : "variable"} `, h("code", focus.name), ".") : null,
        focus && (big || mode.from === "matrix") ? h("button.btn.sm", { onclick: () => go({ view: "matrix" }) }, "← Back to the overview") : null,
        focus && !big && mode.from !== "matrix" ? h("button.btn.sm", { onclick: () => go({ view: "lines", focus: null }) }, "← Back to all lines") : null,
        !focus && !big ? h("button.btn.sm", { onclick: () => go({ view: "matrix" }) }, "Show as table") : null);
      return h("div", bar, h("div.ia-scroll", svg), caption);
    }

    function render() {
      clear(root);
      root.append(mode.view === "matrix" ? matrixView() : lineView(mode.focus));
    }
    render();
    return root;
  }

  function stateMachineBlock(sm) {
    const ids = new Map(sm.states.map((st, i) => [st, `s${i}`]));
    const esc = (t) => String(t).replace(/#/g, "#35;").replace(/"/g, "#quot;").replace(/[<>]/g, (c) => (c === "<" ? "#lt;" : "#gt;")).replace(/:/g, "#58;");
    const lines = ["stateDiagram-v2"];
    for (const [st, id] of ids) lines.push(`  state "${esc(st)}" as ${id}`);
    for (const st of sm.initial || []) if (ids.has(st)) lines.push(`  [*] --> ${ids.get(st)}`);
    for (const t of sm.transitions) if (ids.has(t.source) && ids.has(t.target)) lines.push(`  ${ids.get(t.source)} --> ${ids.get(t.target)} : ${esc(t.action)}`);
    for (const st of sm.terminal || []) if (ids.has(st)) lines.push(`  ${ids.get(st)} --> [*]`);
    return h("div.rv-block", h("h3", `Lifecycle of `, h("code", sm.variable), sm.indexed ? " (for each process)" : ""),
      h("p.rv-hint", "Detected from steps that check and set this variable to fixed values."),
      !sm.complete ? h("p.warn-text", `Some steps touching it could not be resolved: ${(sm.unresolved_actions || []).join(", ")}. The diagram may be incomplete.`) : null,
      createDiagram(lines.join("\n"), { title: `lifecycle of ${sm.variable}` }));
  }

  // Rules -------------------------------------------------------------------------------------

  function invStatus(name) {
    const rep = report();
    if (!rep || !rep.tlc) return { sev: null, text: "Not checked yet" };
    const t = rep.tlc;
    if (t.status === "invariant_violated" && t.violated === name) return { sev: "error", text: "Broken — see “What went wrong”" };
    if ((rep.findings || []).some((f) => f.severity === "error" && f.id === `tlc:invariant-violated:${name}`)) return { sev: "error", text: "Broken" };
    const explored = t.stats && t.stats.left_on_queue === 0 && t.stats.distinct != null;
    const vac = (rep.vacuity || []).find((v) => v.invariant === name);
    if (vac && vac.reachable === false) return { sev: "warning", text: "Always true, but checks nothing" };
    if (t.status === "ok" || (explored && ["invariant_violated", "property_violated"].includes(t.status))) return { sev: "ok", text: `Held in all ${t.stats && t.stats.distinct != null ? fmtInt(t.stats.distinct) + " " : ""}reachable states` };
    if (["invariant_violated", "property_violated", "deadlock"].includes(t.status)) return { sev: "info", text: "Not broken before the check stopped at another problem" };
    if (t.status === "cancelled") return { sev: "warning", text: "Not fully checked (review was stopped)" };
    return { sev: "warning", text: "Not fully checked (the model checker did not finish)" };
  }

  /** On the model page a rule's status sums up every setup (from the guarantees report). */
  function modelRuleStatus(name) {
    const g = G && !G.error ? (G.guarantees || []).find((x) => x.name === name) : null;
    if (!g) return { sev: null, text: G ? "Not listed by any setup" : "…" };
    const SEV = { broken: "error", proved: "ok", checked: "ok", partial: "warning", unchecked: null };
    const TXT = { broken: "Broken in a setup", proved: "Proved for every size", checked: "Held in every state of its setups", partial: "Only partly checked", unchecked: "Not checked yet" };
    return { sev: SEV[g.strength] ?? null, text: TXT[g.strength] || g.strength };
  }

  function rulesSection() {
    const invs = ruleNames().length ? ruleNames() : Object.keys(S.invariants || {});
    const props = propNames();
    const cards = invs.map((n) => ruleCard(n));
    const body = [];
    if (!invs.length) body.push(h("div.banner.warn", h("span.banner-icon", "!"), h("div", h("div.banner-title", "This model checks no rules"), h("div", "Nothing is checked about the states the system can reach, so the model checker can only find crashes and deadlocks."))));
    const invList = h("div.rule-list", cards);
    body.push(invList);
    if (app.notes && S && !S.induced) app.notes.groupReviewed(invList);
    if (props.length) {
      const propList = h("div.rule-list", props.map((p) => ruleCard(p, true)));
      body.push(h("h3", "Things that must eventually happen"), h("p.rv-hint", "Checked over whole runs of the system, not single states."), propList);
      if (app.notes && S && !S.induced) app.notes.groupReviewed(propList);
      const fb = pv().fairnessBlock(ir(), S.definitions);
      if (fb) body.push(fb);
    }
    return section("rules", "What must always be true", `${invs.length} rule${invs.length === 1 ? "" : "s"} checked in every reachable state. Read each one: is it the property your design needs, and is it strong enough?`, ...body);
  }

  function ruleCard(name, temporal = false) {
    const prose = (S.invariants && S.invariants[name]) || (S.definitions && S.definitions[name]);
    const d = def(name);
    let st;
    if (temporal) {
      const t = report() && report().tlc;
      st = !t ? { sev: null, text: "Not checked yet" }
        : t.status === "property_violated" && (!t.violated || t.violated === name) ? { sev: "error", text: "Broken — see “What went wrong”" }
          : t.status === "ok" ? { sev: "ok", text: "Holds" } : { sev: "info", text: "Not reached before the check stopped" };
    } else st = invStatus(name);
    if (modelView()) st = modelRuleStatus(name);
    const vac = report() && (report().vacuity || []).find((v) => v.invariant === name);
    const breakers = temporal ? [] : couldBreak(name);
    const gk = typeof G !== "undefined" && G && (G.guarantees || []).find((g) => g.name === name);
    const kind = KIND_LABEL[(gk && gk.kind) || (temporal ? "property" : "invariant")];
    const hd = ruleHeader(name, {
      docTitle: S.doc_titles ? S.doc_titles[name] : null, headline: S.headlines && S.headlines[name], statement: prose, kind,
      status: st.sev ? sevChip(st.sev, st.text) : h("span.status-pending", st.text),
    }, ctx);
    const docTitle = S.doc_titles ? S.doc_titles[name] : null;
    const card = h(
      "article.rule-card",
      { id: domId(temporal ? "prop" : "inv", name), class: st.sev ? `st-${st.sev}` : "" },
      h("div.rule-head", h("h4", hd.title)),
      hd.author,
      hd.checks,
      d && d.doc && docTitle && moreThanFirst(d.doc) ? h("p.doc.small", d.doc) : null,
      prose && !hd.showsTree && (prose.children || []).length ? h("details.tla-toggle", h("summary", "The rule in full"), h("div.rule-body", renderProse(prose, ctx))) : null,
      breakers.length ? h("div.vline", h("span.vlabel", "Could be broken by"), h("span.chips", breakers.map((a) => refChip("action", a, ctx)))) : null,
      vac ? vacuityLine(vac) : null,
      defSourceToggle(name),
    );
    if (app.notes && S && !S.induced) app.notes.decorate(card, "rule", name, { tools: card.querySelector(".g-title-row") });
    card.addEventListener("mouseenter", () => ruleHover(name, true));
    card.addEventListener("mouseleave", () => ruleHover(name, false));
    return card;
  }

  function ruleVars(name) {
    const set = new Set();
    if (D && D.design) for (const p of D.design.state) if ((p.checked_by || []).includes(name)) set.add(p.variable);
    if (!set.size) { const d = def(name); for (const v of (d && d.vars_read) || []) set.add(v); }
    return set;
  }

  function ruleHover(name, on) {
    if (!wb) return;
    if (!on) { wb.highlightVars(null); if (mini) mini.hide(); return; }
    const vars = ruleVars(name);
    wb.highlightVars(vars);
    const r = wb.el.getBoundingClientRect();
    const visible = r.bottom > 60 && r.top < window.innerHeight - 60;
    if (!visible && mini) mini.show(name, vars);
  }

  function vacuityLine(v) {
    let sev;
    let text;
    if (v.reachable === true) { sev = "ok"; text = "The “if” part of this rule does happen, so the rule really is tested."; }
    else if (v.reachable === false) { sev = "warning"; text = "The “if” part of this rule never happens in any reachable state, so the rule is never really tested."; }
    else { sev = "info"; text = "Could not determine whether the “if” part ever happens."; }
    if (v.states_true != null && v.states_total) {
      const pct = (100 * v.states_true) / v.states_total;
      text += ` It is true in ${fmtInt(v.states_true)} of ${fmtInt(v.states_total)} reachable states (${pct < 1 && pct > 0 ? pct.toFixed(2) : Math.round(pct)}%).`;
      if (v.states_true > 0 && pct < 1) text += " That is rare — the rule is tested only in those few states.";
    }
    const line = h("div.vac", { class: `vac-${sev}` }, sevChip(sev, sev === "ok" ? "Meaningful" : sev === "warning" ? "Vacuous" : "Unknown"), " ", text);
    if (v.antecedent_tla) { const c = h("span.vac-if", " If-part: ", highlightTla(v.antecedent_tla, { inline: true })); line.append(c); }
    if (v.reachable === false) line.append(modelHint("this rule"));
    if (v.note) line.append(h("div.small.muted", v.note));
    if (v.witness && v.witness.length) {
      const det = h("details.tla-toggle", h("summary", "Show a run where it happens"));
      let done = false;
      det.addEventListener("toggle", () => { if (det.open && !done) { done = true; det.append(storyTimeline(v.witness, null)); } });
      line.append(det);
    }
    return line;
  }

  // What went wrong ----------------------------------------------------------------------

  // "Broken right at the start": TLC printed no trace (e.g. "violated by the initial state").
  let startCache = null; // {key, state, states, idx, error, abs: Map(idx -> {state, values, error})}

  const brokenAtStart = (t) => !!t && ["invariant_violated", "property_violated"].includes(t.status) && !(t.trace && t.trace.length);

  function claimRefinement(name) {
    const refs = refinementsNow();
    return refs.find((r) => (r.claim_definitions || []).includes(name)) || (refs.length === 1 && !name ? refs[0] : null);
  }

  async function loadStartStates() {
    const k = key();
    if (startCache && startCache.key === k) return;
    startCache = { key: k, state: "loading", states: [], idx: 0, abs: new Map() };
    try {
      const d = await post("/api/explore/init", app.specParams());
      if (!startCache || startCache.key !== k) return;
      startCache.states = d.states || [];
      startCache.truncated = !!d.truncated;
      startCache.state = "done";
    } catch (e) {
      if (!startCache || startCache.key !== k) return;
      startCache.state = "error";
      startCache.error = e.message;
    }
    renderSection("wrong");
  }

  async function loadAbstractStart(ref, idx) {
    const st = startCache && startCache.states[idx];
    if (!st || startCache.abs.has(idx)) return;
    const k = startCache.key;
    startCache.abs.set(idx, { state: "loading" });
    try {
      const d = await post("/api/abstract_trace", { ...app.specParams(), abstract: ref.abstract_module, trace: [{ index: 1, action: null, values: st.values }, { index: 2, action: null, values: st.values }] }); // (a one-state trace is rejected by abstract_trace)
      if (!startCache || startCache.key !== k) return;
      startCache.abs.set(idx, { state: "done", values: (d.states && d.states[0] && d.states[0].values) || {} });
    } catch (e) {
      if (!startCache || startCache.key !== k) return;
      startCache.abs.set(idx, { state: "error", error: e.message });
    }
    renderSection("wrong");
  }

  function startSection(t) {
    const name = t.violated;
    const ref = claimRefinement(name);
    const body = [];
    body.push(h("p.rv-lead", name ? ["The rule ", refChip("def", name, ctx), " is broken right at the start, before any step happens."] : "A rule is broken right at the start, before any step happens."));
    if (t.summary) body.push(h("p.small.muted", "Model checker: ", t.summary));
    if (!startCache || startCache.key !== key()) loadStartStates();
    const sc = startCache && startCache.key === key() ? startCache : null;
    if (!sc || sc.state === "loading") body.push(h("div.loading-overlay", h("span.spinner"), "Loading the starting state…"));
    else if (sc.state === "error") body.push(h("p.warn-text.small", `The starting state could not be computed: ${sc.error}`));
    else if (!sc.states.length) body.push(h("p.muted", "The model has no starting state."));
    else {
      const n = sc.states.length;
      const head = h("div.row", h("h3", n === 1 ? "The starting state" : `The starting states (${n}${sc.truncated ? "+" : ""})`));
      if (n > 1) {
        const sel = h("select", { "aria-label": "Starting state" }, sc.states.map((_, i) => h("option", { value: String(i), selected: i === sc.idx }, `Starting state ${i + 1} of ${n}`)));
        sel.addEventListener("change", () => { sc.idx = Number(sel.value); renderSection("wrong"); });
        head.append(h("span.grow"), sel);
      }
      body.push(head, renderVarTable(sc.states[sc.idx].values || {}, { order: varNames() }));
      if (ref) {
        const a = sc.abs.get(sc.idx);
        if (!a) loadAbstractStart(ref, sc.idx);
        body.push(h("h3", `What the simple spec ${ref.abstract_module} sees in this state`));
        if (!a || a.state === "loading") body.push(h("div.loading-overlay", h("span.spinner"), "Computing the simple spec's view…"));
        else if (a.state === "error") {
          const ms = mappingSummary(ref);
          if (ms && ms.bad && /model value|non-function|cannot be|not in the domain/i.test(a.error)) {
            body.push(h("p.warn-text", `The simple spec cannot even evaluate this state: ${ms.text.replace(/ \(placeholder.*$/, "")}, a placeholder that is not a value of the kind ${ref.abstract_module} expects. That alone breaks the claim — see “Simple spec ↔ this model”.`),
              h("p.small.muted", `Model checker: ${a.error.replace(/^TLCError: /, "")}`));
          } else body.push(h("p.warn-text.small", `Could not compute the simple spec's view: ${a.error}`));
        }
        else {
          const tb = h("tbody", Object.keys(a.values).sort().map((v) => h("tr", h("td.var", h("span.vname", v)), h("td", renderValue(a.values[v])))));
          body.push(h("table.vtable", h("thead", h("tr", h("th", "Simple-spec variable"), h("th", "Value"))), tb));
          const ms = mappingSummary(ref);
          if (ms && ms.bad) body.push(h("p.small.warn-text", "Every value comes from a fixed placeholder in the mapping, so the simple spec's starting condition cannot hold — see “Simple spec ↔ this model”."));
        }
      }
    }
    return section("wrong", "What went wrong", null, ...body);
  }

  /** Whether "Show what went wrong" has somewhere to land for this setup's current result. */
  function canShowWrong() {
    const t = report() && report().tlc;
    if (!t || t.status === "ok") return false;
    return !!(t.trace && t.trace.length) || brokenAtStart(t);
  }

  function wrongSection() {
    const rep = report();
    const t = rep && rep.tlc;
    if (t && brokenAtStart(t)) return startSection(t);
    if (!t || !(t.trace && t.trace.length) || t.status === "ok") return null;
    const body = [];
    const what = t.status === "invariant_violated" ? ["The rule ", refChip("def", t.violated || "?", ctx), " is broken: the model checker found a short sequence of steps that ends in a state where it is false."]
      : t.status === "property_violated" ? ["The eventually-rule ", t.violated ? refChip("def", t.violated, ctx) : "", " does not hold. Here is a run where the expected thing never happens:"]
        : t.status === "deadlock" ? ["The system can get stuck: after these steps, no step is possible any more."]
          : [t.summary || "The model checker found a problem:"];
    body.push(h("p.rv-lead", ...what));
    const timeline = storyTimeline(t.trace, run.story, { events: run.events, sequence: run.sequence, stepLabels: run.stepLabels, label: "What went wrong" });
    if (t.status === "invariant_violated" && t.violated) {
      const ex = explainCache.get(t.violated);
      const box = h("div.explain", h("h3", "Why the final state breaks the rule"));
      if (!ex || ex.state === "running") box.append(h("div.loading-overlay", h("span.spinner"), "Checking each part of the rule in the last state…"));
      else if (ex.state === "error") box.append(h("div.error-box", ex.error));
      else box.append(explainList(ex.data));
      body.push(box);
    }
    body.push(h("h3", "The steps that lead there"), timeline);
    return section("wrong", "What went wrong", null, ...body);
  }

  function explainList(list) {
    if (!list || !list.length) return h("p.muted", "No breakdown available.");
    return h("ul.explain-list", list.map((c) => h("li", { class: c.holds === true ? "holds" : c.holds === false ? "fails" : "unknown" },
      h("span.ex-mark", { "aria-label": c.holds === true ? "true" : c.holds === false ? "false" : "unknown" }, c.holds === true ? "✓" : c.holds === false ? "✖" : "?"),
      h("div.grow", c.prose ? renderProse(c.prose, ctx) : highlightTla(c.tla, { inline: true }),
        h("div.ex-verdict", c.holds === true ? "true in this state" : c.holds === false ? "FALSE in this state — this is what breaks the rule" : "could not be evaluated")))));
  }

  /** Visual step timeline for a trace (+ optional English story per step). */
  function storyTimeline(trace, story, extras = {}) {
    const visual = storyVisual(trace, story, extras.stepLabels);
    const tools = h("div.story-tools");
    const text = story && story.length ? h("ol.story-text", { hidden: true }, story.map((p) => h("li", renderProse(p, ctx)))) : null;
    const diagram = h("div.story-diagram", { hidden: true });
    const label = extras.label || "Replay";
    let ex = { events: extras.events || null, sequence: extras.sequence || null };
    const ensureExtras = async () => {
      if (ex.events) return ex;
      const d = await post("/api/events", { ...app.specParams(), trace });
      ex = { events: d.events, sequence: d.sequence };
      return ex;
    };
    if (D && D.design) {
      const dBtn = h("button.btn.sm.ghost", { "aria-pressed": "false" }, "Sequence diagram");
      dBtn.addEventListener("click", async () => {
        const show = diagram.hidden;
        diagram.hidden = !show;
        dBtn.setAttribute("aria-pressed", String(show));
        if (show && !diagram.childNodes.length) {
          diagram.append(h("div.loading-overlay", h("span.spinner"), "Drawing…"));
          try {
            const e = await ensureExtras();
            const fig = e.sequence ? createDiagram(e.sequence, { title: `sequence: ${label}` }) : null;
            clear(diagram).append(fig || h("p.muted", "No sequence diagram available."));
            if (fig) fig.rendered.then(() => enhanceStepTexts(fig));
          } catch (err) { clear(diagram).append(h("div.error-box", err.message)); }
        }
      });
      const rBtn = h("button.btn.sm", { title: "Play this run on the design diagram" }, "▶ Replay on the design");
      rBtn.addEventListener("click", async () => {
        try {
          const e = await ensureExtras();
          startReplay({ trace, events: e.events || [], sequence: e.sequence, label });
        } catch (err) { toast(err.message, "error"); }
      });
      tools.append(rBtn, dBtn);
    }
    if (text) {
      const toggle = h("button.btn.sm.ghost", { onclick: () => { const t = text.hidden; text.hidden = !t; visual.hidden = t; toggle.textContent = t ? "Show as timeline" : "Read as text"; } }, "Read as text");
      tools.append(toggle);
    }
    return h("div.story", tools, diagram, visual, text);
  }

  // -- design hero, replay, lifecycle --------------------------------------------------------

  function buildHero() {
    if (mini) { mini.destroy(); mini = null; }
    wb = null;
    player = null;
    wbHero = null;
    if (!D || !D.design) return;
    try {
      wb = createWhiteboard({ design: D.design, ctx });
      mini = createMiniMap(D.design);
    } catch (e) {
      console.error(e);
      D = { error: `Could not draw the design: ${e.message}` };
    }
  }

  async function withAbstract(r) {
    const refs = (S && S.refinements) || [];
    if (!refs.length || r.abstract !== undefined) return r;
    try {
      const d = await post("/api/abstract_trace", { ...app.specParams(), trace: r.trace });
      r.abstract = d.states || [];
      r.abstractModule = d.abstract_module;
      r.describeAbstract = (st) => describeAbstract(st);
    } catch {
      r.abstract = null;
    }
    return r;
  }

  async function startReplay(r) {
    if (!wb) return;
    await withAbstract(r);
    replayRun = r;
    wb.clearSelection();
    if (player) player.pause();
    player = createPlayer(wb, r, { onClose: () => { player = null; replayRun = null; refreshHeroPlayer(); } });
    refreshHeroPlayer();
    const hero = document.getElementById("rv-sec-design");
    if (hero) hero.scrollIntoView({ behavior: "smooth", block: "start" });
    setTimeout(() => player && player.play(), 500);
    renderWatch();
  }

  const playerSlot = h("div.player-slot");
  function refreshHeroPlayer() {
    clear(playerSlot);
    if (player) playerSlot.append(player.el);
    else playerSlot.append(replayChoices());
  }

  function runSources() {
    const out = [];
    const rep = report();
    const t = rep && rep.tlc;
    if (t && t.trace && t.trace.length && t.status !== "ok") out.push({ trace: t.trace, events: run.events || [], sequence: run.sequence, label: "What went wrong", needs: !run.events });
    if (tour && tour.result && tour.result.trace && tour.result.trace.length) out.push({ trace: tour.result.trace, events: tour.events || [], sequence: tour.sequence, label: "A run where every step happens", needs: !tour.events });
    for (const [a, w] of witnesses) if (w.result && w.result.trace && w.result.trace.length) out.push({ trace: w.result.trace, events: w.events || [], sequence: w.sequence, label: `Example of ${a}`, needs: !w.events });
    return out;
  }

  function replayChoices() {
    const box = h("div.replay-choices", h("span.muted.small", "Watch a real run on this diagram:"));
    for (const r of runSources()) box.append(h("button.btn.sm", { onclick: () => startReplay(r) }, `▶ ${r.label}`));
    if (!tour || tour.state === "error" || (tour.result && !(tour.result.trace || []).length)) {
      box.append(h("button.btn.sm", { disabled: !app.cfg || (tour && tour.state === "running"), onclick: findTour, title: "Ask the model checker for a short run in which every step happens at least once" }, tour && tour.state === "running" ? "Finding a run…" : "▶ Find a run where every step happens"));
    }
    if (tour && tour.state === "error") box.append(h("span.small.warn-text", tour.error));
    if (tour && tour.result && !(tour.result.trace || []).length) box.append(h("span.small.muted", tour.result.summary || "No such run was found."));
    return box;
  }

  function findTour() {
    tour = { state: "running" };
    refreshHeroPlayer();
    post("/api/tour", app.specParams())
      .then(({ job }) => pollJob(job, (d) => {
        tour = { state: d.state, result: d.result, events: d.events, sequence: d.sequence, error: d.error };
        refreshHeroPlayer();
        renderWatch();
        if (d.state === "done" && d.result && (d.result.trace || []).length) startReplay({ trace: d.result.trace, events: d.events || [], sequence: d.sequence, label: "A run where every step happens" });
      }))
      .catch((e) => { tour = { state: "error", error: e.message }; refreshHeroPlayer(); });
  }

  function heroSection() {
    if (!D) return section("design", "The design at a glance", null, h("div.loading-overlay", h("span.spinner"), "Drawing the design…"));
    if (D.error || !wb) {
      return section("design", "The design at a glance", null, h("p.muted", D.status === 501 ? "The design view is not available yet." : `The design could not be drawn: ${D.error || "unknown error"}`));
    }
    if (!wbHero) {
      refreshHeroPlayer();
      wbHero = section("design", "The design at a glance", "Who takes part, what each one remembers, and how messages flow. Compare this with the design you had in mind.",
        wb.el, playerSlot, designCaption(D.design));
    } else {
      sections.design = wbHero;
      refreshHeroPlayer();
    }
    requestAnimationFrame(() => wb && wb.redraw());
    return wbHero;
  }

  const watchBox = h("div.watch-body");
  function renderWatch() {
    clear(watchBox);
    const r = replayRun || runSources()[0];
    if (!r) {
      watchBox.append(h("p.muted", "No run to show yet. Find one in the design panel above, or use “Show me an example” on any step."));
      return;
    }
    watchBox.append(h("p.rv-hint", `${r.label}: who does what, in order. `, h("button.linklike", { onclick: () => startReplay(r) }, "Replay it on the design diagram")));
    if (r.sequence) { const fig = createDiagram(r.sequence, { title: r.label }); fig.rendered.then(() => enhanceStepTexts(fig)); watchBox.append(fig); }
    else {
      const holder = h("div.loading-overlay", h("span.spinner"), "Drawing the sequence diagram…");
      watchBox.append(holder);
      post("/api/events", { ...app.specParams(), trace: r.trace }).then((d) => {
        r.events = r.events && r.events.length ? r.events : d.events;
        r.sequence = d.sequence;
        holder.replaceWith(d.sequence ? createDiagram(d.sequence, { title: r.label }) : h("p.muted", "No sequence diagram available."));
      }).catch((e) => holder.replaceWith(h("div.error-box", e.message)));
    }
  }

  function watchSection() {
    if (!D || !D.design) return null;
    renderWatch();
    return section("watch", "Watch it run", "A real run of the model, drawn as messages between participants.", watchBox);
  }

  function lifecycleBlock() {
    const sel = h("select", { "aria-label": "Expression to follow" });
    const input = h("input", { type: "text", placeholder: "or type an expression, e.g. phase", value: lifecycle.expr, "aria-label": "TLA+ expression" });
    const out = h("div.lc-out");
    const fillSel = () => {
      clear(sel);
      sel.append(h("option", { value: "" }, lifecycle.candidates ? (lifecycle.candidates.length ? "Pick something to follow…" : lifecycle.tooBig ? "Too big for suggestions" : "No suggestions") : "Loading suggestions…"));
      for (const c of lifecycle.candidates || []) sel.append(h("option", { value: c, selected: c === lifecycle.expr }, c));
    };
    fillSel();
    if (!lifecycle.candidates && !lifecycle.loadingCandidates && app.cfg) {
      lifecycle.loadingCandidates = true;
      const ctl = new AbortController();
      const timer = setTimeout(() => ctl.abort(), 45000);
      post("/api/lifecycle/candidates", app.specParams(), { signal: ctl.signal })
        .then((d) => { lifecycle.candidates = d.candidates || []; lifecycle.tooBig = d.too_big ? d.message : null; fillSel(); renderOut(); })
        .catch(() => { lifecycle.candidates = []; lifecycle.tooBig = "This model is too big to compute suggestions quickly. Type an expression instead."; fillSel(); renderOut(); })
        .finally(() => clearTimeout(timer));
    }
    const renderOut = () => {
      clear(out);
      if (lifecycle.tooBig && !lifecycle.state) out.append(h("p.small.muted", lifecycle.tooBig));
      if (lifecycle.invalid) { out.append(h("p.warn-text.small", lifecycle.invalid)); return; }
      if (lifecycle.state === "running") out.append(h("div.loading-overlay", h("span.spinner"), `Following ${lifecycle.expr} through every reachable state…`));
      else if (lifecycle.state === "error") out.append(h("div.error-box", lifecycle.error));
      else if (lifecycle.result) {
        const lc = lifecycle.result;
        if (lc.complete === false) out.append(h("p.warn-text.small", "Partial: the state space was too big to explore completely, so some changes may be missing."));
        out.append(h("p.small.muted", `${lc.nodes.length} distinct value${lc.nodes.length === 1 ? "" : "s"}${lc.states_total != null ? ` across ${fmtInt(lc.states_total)} reachable states` : ""}.`));
        if (lifecycle.mermaid) out.append(createDiagram(lifecycle.mermaid, { title: `lifecycle of ${lc.expression}` }));
      }
    };
    const go = () => {
      const expr = (input.value || sel.value || "").trim();
      if (!expr) return;
      const root = (expr.match(/^[A-Za-z_][A-Za-z0-9_]*/) || [""])[0];
      const known = new Set([...varNames(), ...app.definitionIndex().keys()]);
      if (!root || !known.has(root)) {
        const vs = varNames();
        lifecycle.invalid = `“${root || expr}” is not a variable or definition of this model${vs.length ? ` (variables: ${vs.join(", ")})` : ""}.`;
        renderOut();
        return;
      }
      lifecycle.invalid = null;
      lifecycle.expr = expr;
      lifecycle.state = "running";
      renderOut();
      post("/api/lifecycle", { ...app.specParams(), expression: expr })
        .then(({ job }) => pollJob(job, (d) => {
          lifecycle.state = d.state;
          lifecycle.result = d.result;
          lifecycle.mermaid = d.mermaid;
          lifecycle.error = d.error;
          renderOut();
        }))
        .catch((e) => { lifecycle.state = "error"; lifecycle.error = e.message; renderOut(); });
    };
    sel.addEventListener("change", () => { input.value = ""; go(); });
    input.addEventListener("keydown", (ev) => { if (ev.key === "Enter") go(); });
    renderOut();
    return h("div.rv-block", h("h3", "How a value changes over time"),
      h("p.rv-hint", "Pick a piece of state (or any expression) to see every value it can take and which steps move it between values — computed exactly from all reachable states."),
      h("div.row.lc-controls", sel, input, h("button.btn.sm", { onclick: go, disabled: !app.cfg }, "Show")), out);
  }

  function storyVisual(trace, story, stepLabels) {
    const list = h("ol.timeline-v");
    let prev = null;
    const storyFor = (i) => (story && story.length === trace.length ? story[i] : null);
    trace.forEach((st, i) => {
      if (st.kind === "back_to_state") {
        list.append(h("li.tl-step.special", h("div.tl-dot", "⟲"), h("div.tl-body", h("div.tl-title", `…and then back to state ${st.back_to}, repeating forever`), storyFor(i) ? renderProse(storyFor(i), ctx) : null)));
        return;
      }
      if (st.kind === "stuttering") {
        list.append(h("li.tl-step.special", h("div.tl-dot", "⏸"), h("div.tl-body", h("div.tl-title", "…and then nothing happens any more, forever"), storyFor(i) ? renderProse(storyFor(i), ctx) : null)));
        return;
      }
      const changed = prev ? changedVars(prev, st.values) : Object.keys(st.values).sort();
      const last = i === trace.length - 1 || (trace[i + 1] && trace[i + 1].kind !== "state");
      const item = h("li.tl-step", { class: last ? "last" : "" },
        h("div.tl-dot", String(i)),
        h("div.tl-body",
          h("div.tl-title", i === 0 || !st.action ? h("span.chip-step.start", "Start") : refChip("action", actionBase(st.action), { ...ctx, label: () => actionBase(st.action) }),
            stepLabels && stepLabels[i] ? h("span.tl-label", stepLabels[i]) : null,
            h("span.grow"),
            h("button.btn.sm.ghost", { title: "Continue step by step from this state in the Explorer", onclick: () => app.exploreFrom(st.values, `${st.action || "start"} (step ${i})`) }, "Explore from here →")),

          changeList(prev, st.values, changed, i === 0)));
      list.append(item);
      prev = st.values;
    });
    return list;
  }

  function changeList(prev, cur, names, initial) {
    if (!names.length) return h("div.tl-nochange", "Nothing changes in this step.");
    const ul = h("ul.tl-changes");
    for (const n of names) {
      const parts = !initial && prev && n in prev ? deepDiff(n, prev[n], cur[n]) : null;
      if (parts && parts.length && parts.length <= 8) {
        for (const [path, a, b] of parts) {
          const li = h("li", h("code.vn", path), ": ");
          if (a !== undefined) li.append(h("span.before", cut(formatValue(a), 60)), h("span.arrow", " → "));
          li.append(b === undefined ? h("span.before", "(removed)") : h("span.after", cut(formatValue(b), 80)));
          ul.append(li);
        }
        continue;
      }
      const after = formatValue(cur[n]);
      const li = h("li", h("code.vn", n), initial ? " = " : ": ");
      if (!initial && prev && n in prev) li.append(h("span.before", cut(formatValue(prev[n]), 60)), h("span.arrow", " → "));
      li.append(h("span.after", cut(after, 80)));
      if (after.length > 60 || (prev && n in prev && formatValue(prev[n]).length > 60)) {
        const det = h("details.tl-tree", h("summary", "details"));
        let done = false;
        det.addEventListener("toggle", () => { if (det.open && !done) { done = true; det.append(renderValue(cur[n], prev && n in prev ? prev[n] : undefined, { inlineMax: 40 })); } });
        li.append(det);
      }
      ul.append(li);
    }
    return ul;
  }

  /** Element-wise differences of two values of the same shape: [[path, before, after]]; null if not comparable. */
  function deepDiff(path, a, b, depth = 0) {
    const same = (x, y) => canon(x) === canon(y);
    if (same(a, b)) return [];
    const keyed = (v) => {
      if (!v || typeof v !== "object") return null;
      if (v.t === "record") return new Map(v.v.map(([k, x]) => [`.${k}`, x]));
      if (v.t === "fn") return new Map(v.v.map(([k, x]) => [`[${formatValue(k)}]`, x]));
      if (v.t === "seq") return new Map(v.v.map((x, i) => [`[${i + 1}]`, x]));
      return null;
    };
    const ka = keyed(a), kb = keyed(b);
    if (depth > 3 || !ka || !kb || a.t !== b.t) return depth === 0 ? null : [[path, a, b]];
    if (a.t === "seq" && a.v.length !== b.v.length) return [[path, a, b]];
    const out = [];
    for (const k of new Set([...ka.keys(), ...kb.keys()])) {
      const sub = deepDiff(path + k, ka.get(k), kb.get(k), depth + 1);
      if (sub === null) return [[path, a, b]];
      out.push(...sub);
    }
    return out;
  }

  // What can happen --------------------------------------------------------------------

  const actionCards = new Map();

  function happenSection() {
    const acts = actionNames();
    const grid = h("div.action-list");
    actionCards.clear();
    for (const a of acts) {
      const el = h("article.action-card", { id: domId("act", a) });
      actionCards.set(a, el);
      fillActionCard(a, el);
      grid.append(el);
    }
    if (app.notes && S && !S.induced) app.notes.groupReviewed(grid);
    const never = acts.filter((a) => coverage(a) === 0).length;
    return section("happen", "What can happen", `${acts.length} kind${acts.length === 1 ? "" : "s"} of step. Each step is allowed only when its conditions hold.${never ? ` ${never} of them never happen in this model.` : ""}`, grid);
  }

  function actionBody(name, { compact = false } = {}) {
    const a = (S.actions || {})[name];
    if (!a) return h("p.muted", "No summary available.");
    const box = h("div.when-then");
    const d = def(name);
    const doc = String(a.doc || (d && d.doc) || "").trim().replace(/\s+/g, " ");
    const sumText = a.summary ? plainText(a.summary.text).trim().replace(/\s+/g, " ") : "";
    // The card title already shows the author's comment; skip a summary that just repeats it.
    const dt = S.doc_titles ? S.doc_titles[name] : null;
    if (a.summary && (compact || !doc || (sumText !== doc && sumText !== firstSentence(doc) && sumText !== dt))) box.append(h("div.act-summary", renderProse(a.summary, ctx)));
    if (a.quantifiers && a.quantifiers.length) box.append(h("div.wt-row", h("div.wt-label", "For"), h("div.wt-items", a.quantifiers.map((q) => renderProse(q, ctx)))));
    box.append(h("div.wt-row", h("div.wt-label.when", "When"), h("div.wt-items", a.when && a.when.length ? a.when.map((p) => renderProse(p, ctx)) : h("span.muted", "always allowed (no conditions)"))));
    box.append(h("div.wt-row", h("div.wt-label.then", "Then"), h("div.wt-items",
      (a.then || []).map((e) => renderProse(e.prose, ctx)),
      (a.other || []).map((p) => renderProse(p, ctx)),
      !(a.then || []).length && !(a.other || []).length ? h("span.muted", "nothing changes") : null)));
    if (a.unchanged && a.unchanged.length) {
      const chips = h("span.chips", a.unchanged.map((v) => refChip("var", v, ctx)));
      if (a.unchanged.length > 4) {
        const n = a.unchanged.length;
        const changes = (a.then || []).length || (a.other || []).length;
        chips.hidden = true;
        const btn = h("button.linklike.small", { "aria-expanded": "false" }, "show");
        btn.addEventListener("click", () => {
          chips.hidden = !chips.hidden;
          btn.textContent = chips.hidden ? "show" : "hide";
          btn.setAttribute("aria-expanded", String(!chips.hidden));
        });
        box.append(h("div.wt-row.keeps", h("div.wt-label", "Keeps"), h("div.wt-items", h("span.muted", `Leaves ${changes ? "the other " : "all "}${n} variables unchanged `), "(", btn, ")", chips)));
      } else {
        box.append(h("div.wt-row.keeps", h("div.wt-label", "Keeps"), h("div.wt-items", chips, h("span.muted", " unchanged"))));
      }
    }
    if (a.uncertain) box.append(h("p.warn-text.small", "Parts of this step could not be fully analysed; check the TLA+."));
    return box;
  }

  function fillActionCard(name, el) {
    clear(el);
    const cov = coverage(name);
    let covEl = null;
    if (cov === 0) covEl = sevChip("warning", "Never happens");
    else if (typeof cov === "number") covEl = h("span.cov-chip", { title: COVERAGE_TITLE }, COVERAGE_LABEL(cov));
    else if (report()) covEl = h("span.cov-chip.muted", "not measured");
    const a = (S.actions || {})[name] || {};
    const title = a.params && a.params.length ? `${name}(${a.params.join(", ")})` : name;
    const w = witnesses.get(name);
    const docTitle = S.doc_titles ? S.doc_titles[name] : null;
    el.append(...[
      h("div.rule-head", h("h4", h("div.g-title-row", h("span.g-rule-name", title), h("span.g-kind-tag", "step"), h("span.grow"), covEl))),
      docTitle ? h("div.g-author", h("span.g-author-text", docTitle),
        h("span.g-src-tag.author", { title: "Written by whoever wrote the spec (possibly an AI). Compare it with what the step actually does, below." }, "author's description · unverified")) : null,
      actionBody(name),
      h("div.row.act-tools",
        h("button.btn.sm", { onclick: () => witness(name), disabled: !app.cfg || (w && w.state === "running"), title: "Ask the model checker for the shortest run that ends with this step" }, w && w.result ? "↻ Show another example" : "▶ Show me an example"),
        defSourceToggle(name)),
    ].filter(Boolean));
    if (app.notes && S && !S.induced) app.notes.decorate(el, "step", name, { tools: el.querySelector(".g-title-row") });
    if (cov === 0) {
      el.classList.add("never");
      el.append(modelHint("this step"));
    }
    if (w) {
      const box = h("div.witness");
      if (w.state === "running") box.append(h("div.loading-overlay", h("span.spinner"), "Searching for the shortest run that ends with this step…"));
      else if (w.state === "error") box.append(h("div.error-box", w.error || "failed"));
      else if (w.result && w.result.trace && w.result.trace.length) box.append(h("p.rv-hint", `Shortest run that ends with ${name} (${w.result.trace.length - 1} step${w.result.trace.length === 2 ? "" : "s"}):`), storyTimeline(w.result.trace, w.story, { events: w.events, sequence: w.sequence, stepLabels: w.stepLabels, label: `Example of ${name}` }));
      else if (w.result && !["not_found", "ok"].includes(w.result.status)) box.append(h("div.banner.err", h("span.banner-icon", "✖"), h("div", h("div.banner-title", "The search for an example failed"), h("div.small", w.result.summary || w.result.status))));
      else box.append(h("div.banner.warn", h("span.banner-icon", "!"), h("div", h("div.banner-title", "This step can never happen"), h("div", w.result && w.result.summary ? w.result.summary : "No reachable state allows it. Is a condition too strict, or is the setup too small?"), modelHint("this step"))));
      el.append(box);
    }
  }

  function renderActionCard(name) {
    const el = actionCards.get(name);
    if (el) fillActionCard(name, el);
  }

  // Not covered -----------------------------------------------------------------------

  function gapsSection() {
    const items = [];
    const model = ir() && ir().model;
    const checked = new Set([...ruleNames(), ...propNames()]);
    const uncheckedInv = [];
    if (ir()) for (const m of ownModules()) for (const d of m.definitions || []) if ((d.roles || []).some((r) => r === "invariant" || r === "type_invariant") && !checked.has(d.name)) uncheckedInv.push(d.name);
    if (uncheckedInv.length) items.push(h("li", sevChip("warning", "Not checked"), " These look like rules but this model does not check them: ", uncheckedInv.map((n) => refChip("def", n, ctx))));
    const never = actionNames().filter((a) => coverage(a) === 0);
    if (never.length) items.push(h("li", sevChip("warning", "Never happens"), " These steps never happen in this setup, so nothing about them is tested: ", joinChips(never.map((a) => refChip("action", a, ctx))), modelHint("these steps")));
    if (model && !(model.properties || []).length) items.push(h("li", sevChip("info", "No liveness"), " Nothing checks that good things eventually happen (e.g. “every request gets a reply”). Only “bad things never happen” is checked."));
    if (model && model.check_deadlock === false) items.push(h("li", sevChip("info", "Deadlocks ignored"), " This model does not report states where the system gets stuck."));
    if (!model) items.push(h("li", sevChip("warning", "No setup"), " No setup (.cfg) is selected, so nothing can be checked."));
    for (const f of findings().filter((f) => ["model", "analysis"].includes(f.category) && f.severity !== "ok")) items.push(h("li", sevChip(f.severity), " ", h("strong", f.title), f.detail ? [" — ", renderInlineMarkup(f.detail, ctx)] : null));
    items.push(h("li", sevChip("info", "Limited size"), " Everything above was only checked for the small setup listed under “The setup being checked”. Bugs that need more servers, clients or steps can be missed."));
    return section("gaps", "What's not covered", "Model checking proves things only about what the model contains.", h("ul.gaps", items));
  }

  // -- proofs, trust, mutations -----------------------------------------------------------

  let _pv = null;
  function pv() {
    if (!_pv) _pv = createProofViews({
      ctx, sevChip, storyTimeline, sections, section, domId, getStatic: () => S, actionNames, actionBody, stepLink,
      decorateTheorem: (card, name, path) => { if (app.notes && S && !S.induced) app.notes.decorate(card, "proof", name, { path, tools: card.querySelector(".rule-head") }); },
    });
    return _pv;
  }

  function proofList() {
    const rep = report();
    const base = (rep && rep.proofs && rep.proofs.length ? rep.proofs : (S && S.proofs) || []);
    const staticByModule = new Map(((S && S.proofs) || []).map((p) => [p.module, p]));
    return base.map((p) => {
      const o = proofOverride.get(p.module) || p;
      return { ...o, rel_path: o.rel_path || p.rel_path || (staticByModule.get(p.module) || {}).rel_path };
    });
  }

  function proofsSectionEl() {
    const rep = report();
    return pv().proofsSection(proofList(), (rep && rep.inductiveness) || [], (S && S.proof_conjuncts) || {}, { onCheck: checkProof, checking: proofChecks });
  }

  function rerenderProofs() {
    const old = sections.proofs;
    const fresh = proofsSectionEl();
    if (old && fresh) old.replaceWith(fresh);
    else render();
  }

  async function checkProof(rep) {
    const st = { state: "running", progress: [] };
    proofChecks.set(rep.module, st);
    rerenderProofs();
    try {
      const { job } = await post("/api/proof", { ...app.specParams(), proof: rep.rel_path || undefined });
      const tick = async () => {
        const d = await get(`/api/jobs/${job}?since=999999999`);
        st.progress = d.progress || [];
        if (d.state === "running") {
          rerenderProofs();
          setTimeout(tick, 800);
          return;
        }
        st.state = d.state;
        st.error = d.error;
        for (const p of (d.result && d.result.proofs) || []) proofOverride.set(p.module, p);
        loadGuarantees();
        if (d.state === "done") toast("TLAPS finished", "ok", 2500);
        rerenderProofs();
      };
      tick();
    } catch (e) {
      st.state = "error";
      st.error = e.message;
      rerenderProofs();
    }
  }

  // -- main render ---------------------------------------------------------------------

  function renderSection(id) {
    const old = sections[id];
    if (!S) return;
    const fresh = id === "wrong" ? wrongSection() : null;
    if (old && fresh) old.replaceWith(fresh);
    else if (!old && fresh) render();
    else if (old && !fresh) old.remove();
  }

  function render() {
    clear(root);
    for (const k of Object.keys(sections)) delete sections[k];
    if (!app.spec) {
      root.append(h("div.empty", h("div.big", "◇"), h("div", "Pick a model to review in the list on the left.")));
      return;
    }
    root.append(header());
    if (sErr) {
      root.append(h("div.banner.err", h("span.banner-icon", "✖"), h("div", h("div.banner-title", "Could not read this spec"), h("div.error-box", sErr.message),
        sErr.status === 501 ? h("p.small.muted", "The review engine is not installed yet.") : null)));
      return;
    }
    if (!S) {
      root.append(h("div.loading-overlay", h("span.spinner"), "Reading the spec…"));
      return;
    }
    if (S.ok === false) {
      root.append(h("div.banner.err", h("span.banner-icon", "✖"), h("div", h("div.banner-title", "The spec has errors and cannot be fully understood"), h("div", "Open “Source” under Technical to see them."))));
    }
    if (!modelView()) { renderSetupPage(); return; }
    if (app.notes && S && !S.induced) root.append(app.notes.progress(() => (S ? { rules: [...ruleNames(), ...propNames()], steps: actionNames() } : {})));
    const setupsEl = setupsSection();
    if (setupsEl) root.append(setupsEl);
    root.append(guaranteesSection());
    if (S.errors && Object.keys(S.errors).length) {
      root.append(h("details.rv-errors", h("summary", `Some parts of the review are unavailable (${Object.keys(S.errors).join(", ")})`), h("pre.log", Object.entries(S.errors).map(([k, v]) => `${k}: ${v}`).join("\n"))));
    }
    if (S.induced) {
      const inf = app.inducedInfo && app.inducedInfo.path === app.spec ? app.inducedInfo : null;
      root.append(h("div.banner.info.induced-banner", h("span.banner-icon", "i"), h("div.grow",
        h("div.banner-title", "You are reviewing the simple spec"),
        h("div", inf ? `This is ${inf.abstract_module}, checked with the constants of ${inf.impl.path} · ${basename(inf.impl.cfg)}. It is a generated, read-only model kept outside your folder.` : "This is a generated, read-only model kept outside your folder."),
        inf ? h("button.btn.sm", { style: { marginTop: "6px" }, onclick: () => { app.openModel(inf.impl.path); } }, `← Back to ${stem(inf.impl.path)}`) : null)));
    }
    const refsNow = refinementsNow();
    if (refsNow.length) {
      root.append(refinementPanel(refsNow, { report: report(), cfg: app.cfg, propertyNames: propNames() },
        { onReviewAbstract: () => openAbstract(), onCompare: () => { const el = sections.refine || document.getElementById("rv-sec-refine"); if (el) scrollToEl(el); } }, sevChip));
    }
    root.append(heroSection());
    root.append(pv().trustPanel(report(), false, trustExtra()));
    const nav = h("nav.rv-nav", { "aria-label": "Review sections" });
    root.append(nav);
    const secs = [watchSection(), refineSection(), describeSection(), rulesSection(), proofsSectionEl(), happenSection(), gapsSection()].filter(Boolean);
    for (const s of secs) {
      root.append(s);
      const hd = s.querySelector("h2");
      nav.append(h("button.rv-nav-link", { onclick: () => scrollToEl(s) }, hd.textContent));
    }
    applyPending();
    root.append(h("footer.rv-foot", "Everything on this page is derived mechanically from the TLA+ and the model checker — nothing is guessed. Hover any sentence to see the exact TLA+ it describes. ",
      h("button.linklike", { onclick: () => app.setTab("overview") }, "Technical documentation →")));
  }

  function onSpec() {
    const k = key();
    if (k === lastKey) return;
    lastKey = k;
    witnesses.clear();
    explainCache = new Map();
    highlight = null;
    proofChecks.clear();
    proofOverride.clear();
    tour = null;
    replayRun = null;
    refine = null;
    G = null;
    checkAll = null;
    lifecycle = { candidates: null, state: null, result: null, mermaid: null, error: null, expr: "" };
    if (mini) { mini.destroy(); mini = null; }
    D = null; wb = null; wbHero = null; player = null;
    run = runs.get(k) || null;
    if (app.spec) { SD = null; loadStatic(); loadSetups(); reattach().then(render); }
    else render();
  }

  app.on("spec", onSpec);
  app.on("view", () => { run = runs.get(key()) || null; render(); });
  // The spec changed on disk: reload quietly, keeping runs, marks, scroll.
  app.on("disk-change", () => { if (app.spec) { loadStatic({ quiet: true }); loadSetups(); } });
  app.on("theme", () => { if (!panel.hidden) render(); });
  app.on("notation", () => render());
  app.on("analysis", () => {
    const a = app.analysis;
    if (a && !a.loading && S) render();
  });
  // Saving a file changes the spec: refresh the static review.
  app.on("saved", debounce(() => { if (app.spec) { loadStatic({ quiet: true }); loadSetups(); } }, 300));

  render();
  return {
    onShow() {},
    run: startRun,
    reloadModels: loadModels,
    get busy() { return !!(run && run.state === "running"); },
    scrollTo(id) {
      if (sections[id]) { app.pendingSection = null; scrollToEl(sections[id]); }
    },
    openRef,
    get models() { return models; },
  };
}
