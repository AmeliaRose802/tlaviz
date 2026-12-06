// Refinement ("this complex model behaves like a simpler spec") views for the Review page.
import { h, clear, append, fmtInt, basename } from "./util.js";
import { renderProse, refChip, highlightTla } from "./prose.js";
import { formatValue } from "./values.js";
import { createDiagram } from "./markdown.js";

const cut = (s, n) => (s.length > n ? s.slice(0, n - 1) + "…" : s);

function firstParagraph(doc) {
  if (!doc) return "";
  return doc.split(/\n\s*\n/)[0].replace(/\s+/g, " ").trim();
}

/** Status of the refinement claim for the model under review. */
export function claimStatus(ref, { report, cfg, propertyNames }) {
  const dyn = report && (report.refinements || []).find((r) => r.abstract_module === ref.abstract_module);
  const claims = ref.claim_definitions || [];
  const checkedHere = claims.some((c) => (propertyNames || []).includes(c)) || (cfg && (ref.checked_by_cfg || []).some((c) => basename(c) === basename(cfg)));
  if (dyn && dyn.status) {
    const map = { holds: ["ok", "Checked: it behaves like the simple spec"], violated: ["error", "Broken: it does NOT behave like the simple spec"], unchecked: ["warning", "Not checked by this model"], unknown: ["info", "Could not be determined"] };
    const [sev, text] = map[dyn.status] || ["info", dyn.status];
    return { sev, text, checkedHere, dyn };
  }
  const t = report && report.tlc;
  if (!checkedHere) {
    if ((ref.checked_by_theorem || []).length) return { sev: "info", text: `Claimed by a proof (${ref.checked_by_theorem.join(", ")}), not by this model`, checkedHere };
    return { sev: "warning", text: "Claimed, but this model does not check it", checkedHere };
  }
  if (!t) return { sev: null, text: "Checked by this model — run the review to see the result", checkedHere };
  if (t.status === "property_violated" && (!t.violated || claims.includes(t.violated))) return { sev: "error", text: "Broken: it does NOT behave like the simple spec", checkedHere };
  if (t.status === "ok") return { sev: "ok", text: "Checked: it behaves like the simple spec", checkedHere };
  return { sev: "info", text: "Not determined (the check stopped at another problem)", checkedHere };
}

/** Trust question 8, answered from the refinement evidence. */
export function refinementTrustQuestion(refs, opts) {
  if (!refs || !refs.length) return null;
  const parts = [];
  let verdict = "ok";
  for (const ref of refs) {
    const st = claimStatus(ref, opts);
    const dyn = st.dyn;
    if (st.sev === "error") verdict = "error";
    else if (st.sev !== "ok" && verdict !== "error") verdict = st.sev === null ? "unknown" : "warning";
    parts.push(`${ref.abstract_module}: ${st.text.toLowerCase()}.`);
    if (!(ref.checked_by_cfg || []).length && !(ref.checked_by_theorem || []).length) parts.push("No model or proof checks this claim at all.");
    const never = (dyn && dyn.abstract_actions_never_matched) || [];
    if (never.length) { parts.push(`The simple spec's ${never.join(", ")} never happens in this model, so that part is not exercised.`); if (verdict === "ok") verdict = "warning"; }
    const frozen = (dyn && dyn.abstract_variables_never_changing) || [];
    if (frozen.length) { parts.push(`${frozen.join(", ")} never changes in the simple spec's view — the claim may be vacuous for it.`); if (verdict === "ok") verdict = "warning"; }
    if (ref.abstract_has_fairness && !ref.claim_includes_fairness) parts.push("The simple spec's fairness (eventually-guarantees) is not part of the checked claim.");
  }
  return { id: "refinement", question: "Does it really behave like the simpler spec?", verdict, answer: parts.join(" "), finding_ids: [] };
}

/**
 * The "Behaves like a simpler spec" panel shown right after the verdict.
 * actions: {onReviewAbstract(ref), onCompare(ref)}
 */
export function refinementPanel(refs, opts, actions, sevChip) {
  const box = h("section.refine-panel", { id: "rv-sec-refine-panel", "aria-label": "Behaves like a simpler spec" });
  box.append(h("div.refine-kicker", "Behaves like a simpler spec"));
  for (const ref of refs) {
    const st = claimStatus(ref, opts);
    const doc = firstParagraph(ref.abstract_doc);
    box.append(h("div.refine-item",
      h("div.refine-main",
        h("div.refine-title", "Review this first: ", h("strong", ref.abstract_module)),
        doc ? h("p.refine-doc", doc) : null,
        h("p.small.muted", "This model claims that, seen from outside, it behaves exactly like ", h("code", ref.abstract_module),
          (ref.claim_definitions || []).length ? [" (the claim is ", ...ref.claim_definitions.map((c) => h("code", c)), ")"] : "",
          ". The simple spec is much easier to review: if you agree with it, and the claim is checked, the complex model inherits its guarantees."),
        h("div.row", st.sev ? sevChip(st.sev, st.text) : h("span.status-pending", st.text),
          (ref.checked_by_cfg || []).length ? h("span.small.muted", `checked by: ${ref.checked_by_cfg.map((c) => basename(c)).join(", ")}`) : null,
          (ref.checked_by_theorem || []).length ? h("span.small.muted", `proved by: ${ref.checked_by_theorem.join(", ")}`) : null)),
      h("div.refine-actions",
        h("button.btn.primary", { onclick: () => actions.onReviewAbstract(ref), disabled: !opts.cfg, title: opts.cfg ? "Open the simple spec's review, using this model's constants" : "Select a model first" }, "Review the simple spec →"),
        h("button.btn", { onclick: () => actions.onCompare(ref) }, "Compare side by side ↓"))));
  }
  return box;
}

/** Mapping rows + side-by-side abstract/impl state; hover a row to see where its value comes from. */
export function sideBySide(ref, { absDesign, implDesign, ctx, onHover, mappingMermaid }) {
  const implVars = new Set((implDesign && implDesign.state.map((p) => p.variable)) || []);
  const rows = h("div.map-rows");
  const implPanel = h("div.map-impl");
  const absPanel = h("div.map-abs");
  const implChips = new Map();
  const groups = new Map();
  for (const p of (implDesign && implDesign.state) || []) {
    const g = p.owner || "Whole system";
    if (!groups.has(g)) groups.set(g, []);
    groups.get(g).push(p);
  }
  if (!groups.size) for (const m of ref.mapping) for (const v of m.impl_variables || []) { if (!groups.has("State")) groups.set("State", []); if (!groups.get("State").some((p) => p.variable === v)) groups.get("State").push({ variable: v }); }
  for (const [g, ps] of groups) {
    const box = h("div.map-group", h("div.map-group-title", g));
    for (const p of ps) {
      const c = h("span.map-chip", { title: p.variable }, p.variable);
      implChips.set(p.variable, c);
      box.append(c);
    }
    implPanel.append(box);
  }
  const absChips = new Map();
  const absByActor = new Map();
  const absVars = ref.mapping.filter((m) => m.kind === "variable");
  for (const m of absVars) {
    const owner = absDesign ? (absDesign.state.find((p) => p.variable === m.abstract_name) || {}).owner : null;
    const g = owner || "The simple spec";
    if (!absByActor.has(g)) absByActor.set(g, []);
    absByActor.get(g).push(m.abstract_name);
  }
  for (const [g, vs] of absByActor) {
    const box = h("div.map-group.abs", h("div.map-group-title", g));
    for (const v of vs) {
      const c = h("button.map-chip.abs", { type: "button", onmouseenter: () => hover(v), onfocus: () => hover(v), onclick: () => hover(v, true) }, v);
      absChips.set(v, c);
      box.append(c);
    }
    absPanel.append(box);
  }
  const rowEls = new Map();
  for (const m of absVars) {
    const row = h("div.map-row", { tabIndex: 0, onmouseenter: () => hover(m.abstract_name), onfocus: () => hover(m.abstract_name) },
      h("div.map-row-abs", h("code", m.abstract_name)),
      h("div.map-row-arrow", { title: m.implicit ? "the same-named variable" : "computed from" }, "←"),
      h("div.map-row-impl",
        m.implicit
          ? h("span.small", "the same-named variable of this model ", h("span.chip.small", "same name"))
          : [m.prose ? renderProse(m.prose, ctx) : null, h("details.tla-toggle", h("summary", "Show TLA+"), highlightTla(m.tla))],
        (m.impl_variables || []).length ? h("div.map-uses", "computed from ", (m.impl_variables || []).map((v) => h("code.map-use", v))) : null));
    rowEls.set(m.abstract_name, row);
    rows.append(row);
  }
  const consts = ref.mapping.filter((m) => m.kind === "constant");
  const constLine = consts.length
    ? h("p.small.muted", "Constants passed through: ", consts.map((m) => (m.implicit ? h("code", m.abstract_name) : h("span", h("code", m.abstract_name), " ← ", h("code", cut(m.tla, 40))))).reduce((a, x, i) => (i ? [...a, ", ", x] : [x]), []))
    : null;

  function hover(name, sticky) {
    const m = ref.mapping.find((x) => x.abstract_name === name);
    const uses = new Set((m && m.impl_variables) || []);
    if (m && m.implicit && implVars.has(name)) uses.add(name);
    for (const [v, c] of implChips) c.classList.toggle("on", uses.has(v));
    for (const [v, c] of absChips) c.classList.toggle("on", v === name);
    for (const [v, r] of rowEls) r.classList.toggle("on", v === name);
    if (onHover) onHover(uses, sticky);
  }
  const grid = h("div.map-grid",
    h("div.map-col", h("div.map-col-head", "Simple spec (what users see)"), absPanel),
    h("div.map-col.mid", h("div.map-col-head", "How each simple value is computed from this model"), rows),
    h("div.map-col", h("div.map-col-head", "This model (the implementation)"), implPanel));
  grid.addEventListener("mouseleave", () => { for (const c of [...implChips.values(), ...absChips.values(), ...rowEls.values()]) c.classList.remove("on"); if (onHover) onHover(null); });
  const out = h("div.map-wrap", grid, constLine);
  if (mappingMermaid) {
    const det = h("details.tla-toggle", h("summary", "Mapping as a diagram"));
    let done = false;
    det.addEventListener("toggle", () => { if (det.open && !done) { done = true; det.append(createDiagram(mappingMermaid, { title: "refinement mapping" })); } });
    out.append(det);
  }
  return out;
}

/** Implementation steps grouped under the abstract step they perform. */
export function correspondenceBlock(ref, { ctx, sevChip, abstractActions, correspondenceMermaid }) {
  const corr = ref.correspondence || [];
  if (!corr.length) {
    return h("div.rv-block", h("h3", "Which steps do what in the simple spec"),
      h("p.muted", "Run the review (with a model that checks the claim) to see which steps of this model perform which step of the simple spec."));
  }
  const groups = new Map();
  for (const c of corr) {
    const k = c.abstract_action || "";
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(c);
  }
  const order = [...new Set([...(abstractActions || []), ...[...groups.keys()].filter((k) => k)])];
  const cards = [];
  for (const a of order) {
    const list = groups.get(a) || [];
    const total = list.reduce((s, c) => s + (c.count || 0), 0);
    cards.push(h("div.corr-card", { class: list.length ? "" : "never" },
      h("div.corr-head", h("span.corr-abs", a), list.length ? h("span.cov-chip", `${fmtInt(total)} step${total === 1 ? "" : "s"}`) : sevChip("warning", "never performed")),
      list.length ? h("div.corr-impl", list.map((c) => h("span.corr-step", refChip("action", c.impl_action, ctx), c.count != null ? h("span.faint.small", ` ×${fmtInt(c.count)}`) : null)))
        : h("p.small", "No step of this model ever performs this simple-spec step, so this part of the claim is not exercised.")));
  }
  const invisible = groups.get("") || [];
  if (invisible.length) {
    cards.push(h("div.corr-card.invisible",
      h("div.corr-head", h("span.corr-abs", "No visible effect"), h("span.small.muted", "internal work: the simple spec does not change")),
      h("div.corr-impl", invisible.map((c) => h("span.corr-step", refChip("action", c.impl_action, ctx), c.count != null ? h("span.faint.small", ` ×${fmtInt(c.count)}`) : null)))));
  }
  const warn = [];
  for (const a of ref.abstract_actions_never_matched || []) if (!order.includes(a)) warn.push(h("li", sevChip("warning", "Never performed"), " ", h("code", a)));
  for (const v of ref.abstract_variables_never_changing || []) warn.push(h("li", sevChip("warning", "Never changes"), " the simple spec's ", h("code", v), " never changes in this model, so the claim says nothing about it."));
  return h("div.rv-block", h("h3", "Which steps do what in the simple spec"),
    h("p.rv-hint", "Every step of this model either performs one step of the simple spec, or has no visible effect (internal work such as hand-offs, retries and lost messages). Counted exactly over all reachable states."),
    h("div.corr-grid", cards), warn.length ? h("ul.gaps", warn) : null,
    correspondenceMermaid ? createDiagram(correspondenceMermaid, { title: "step correspondence" }) : null);
}

/** One-line description of an abstract trace state for the two-level replay. */
export function describeAbstract(st, prev) {
  if (!st) return null;
  const changed = st.changed || [];
  if (!st.abstract_action && !changed.length) return { visible: false, text: "Invisible to the simple spec (internal step)." };
  const vals = changed.map((v) => `${v} = ${cut(formatValue(st.values[v]), 50)}`);
  return { visible: true, text: `${st.abstract_action ? `${st.abstract_action} happened` : "Changed"}${vals.length ? ` — ${vals.join(", ")}` : ""}` };
}

export { clear, append };
