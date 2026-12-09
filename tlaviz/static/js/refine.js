// Refinement ("this complex model behaves like a simpler spec") views for the Review page.
import { h, clear, append, fmtInt, basename } from "./util.js";
import { renderProse, renderInlineMarkup, refChip, highlightTla } from "./prose.js";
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

/**
 * The refinement mapping as one calm table. Each row reads "what the simple spec calls X is, in this
 * model, …": same-name variables grouped in one row, renames as one line, fixed values (constants)
 * grouped, and computed values as one short sentence with the full English + TLA+ under "Details".
 * opts: {absDesign, ctx, mappingMermaid, setupConstants: [{name, value, phrase}]}
 */
export function sideBySide(ref, { absDesign, ctx, mappingMermaid, setupConstants }) {
  const consts = new Map((setupConstants || []).map((c) => [c.name, c]));
  const docs = ref.abstract_variable_docs || {};
  const absVars = ref.mapping.filter((m) => m.kind === "variable");
  const ident = (m) => (/^[A-Za-z_]\w*$/.test(String(m.tla).trim()) ? String(m.tla).trim() : null);
  const isConstant = (m) => !m.implicit && !(m.impl_variables || []).length;
  const isRename = (m) => !m.implicit && ident(m) && (m.impl_variables || []).length === 1 && m.impl_variables[0] === ident(m);
  const allConstant = absVars.length > 0 && absVars.every(isConstant);
  const firstSentence = (t) => { const x = String(t || "").replace(/\s+/g, " ").trim(); const mm = /^(.+?[.!?])(\s|$)/.exec(x); return mm ? mm[1] : x; };
  const nameCell = (names) => h("td.map-names",
    names.map((n, i) => [i ? ", " : "", h("code", n)]),
    names.length > 1 ? h("div.small.muted", `${names.length} variables`) : docs[names[0]] ? h("div.map-meaning", firstSentence(docs[names[0]])) : null);
  const readsCell = (vars) => h("td.map-reads", vars.length ? h("span.map-reads-label", "Reads ") : null,
    vars.length ? vars.map((v, i) => [i ? " " : "", refChip("var", v, ctx)]) : h("span.muted", "nothing"));

  const rows = [];
  const same = absVars.filter((m) => m.implicit);
  if (same.length) {
    rows.push(h("tr", nameCell(same.map((m) => m.abstract_name)), h("td", "the same variables in both specs ", h("span.small.muted", "(used automatically)")), readsCell(same.map((m) => m.abstract_name))));
  }
  const groups = new Map();
  for (const m of absVars.filter((x) => !x.implicit)) {
    const k = String(m.tla).replace(/\s+/g, " ").trim();
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(m);
  }
  for (const list of groups.values()) {
    const m = list[0];
    const names = list.map((x) => x.abstract_name);
    const id = ident(m);
    let how;
    if (isRename(m)) {
      how = h("td", "this model's ", h("code", id), h("span.small.muted", " (renamed)"));
    } else if (isConstant(m)) {
      const c = id ? consts.get(id) : null;
      how = h("td", h("code", cut(String(m.tla), 60)),
        h("div.map-const", "a fixed value — never changes", c ? h("span", ` · ${id} = `, h("code", c.value), " in this setup") : null));
    } else {
      // the top sentence of the English (its where-clauses stay in Details)
      const top = m.prose && !m.prose.fallback ? String(m.prose.text).replace(/,?\s*which is:\s*$/, "") : "";
      const leaf = top && top.length <= 220 && !/:\s*$/.test(top) ? top : null;
      const sentence = m.doc_title
        ? h("span", m.doc_title, " ", h("span.g-src-tag.author", { title: "Written by the spec's author (possibly an AI); compare with the details." }, "author's description · unverified"))
        : m.headline ? h("span", renderInlineMarkup(m.headline, ctx))
          : leaf ? h("span", renderInlineMarkup(leaf, ctx))
            : h("span", "computed by ", h("code", id || cut(String(m.tla), 60)), h("span.small.muted", " — see details"));
      const details = h("details.map-details", h("summary", "Details"),
        m.prose ? renderProse(m.prose, ctx) : null, highlightTla(m.tla));
      how = h("td", sentence, details);
    }
    rows.push(h("tr", { class: isConstant(m) ? "is-const" : "" }, nameCell(names), how, readsCell(isConstant(m) ? [] : (m.impl_variables || []))));
  }
  const table = h("table.map-table",
    h("thead", h("tr", h("th", `In ${ref.abstract_module}`), h("th", "is, in this model, …"), h("th", ""))),
    h("tbody", rows));

  const names = absVars.map((m) => m.abstract_name);
  const lead = h("p.map-lead",
    "The simpler spec ", h("strong", ref.abstract_module), " talks about its own variables (",
    names.slice(0, 3).map((n, i) => [i ? ", " : "", h("code", n)]), names.length > 3 ? ", …" : "",
    "). To compare it with this model, each of those is computed from this model's state as shown below. Read each row as: “what the simple spec calls ",
    h("code", names[0] || "x"), " is, in this model, …”.");

  const callout = allConstant
    ? h("div.map-callout",
      h("strong", "None of the simple spec's variables are computed from this model's state yet."),
      " Every one is set to a fixed value, so under this mapping the simple spec can never change and the claim cannot hold. ",
      "Each variable needs a real mapping: the same-named variable of this model (used automatically), an expression over this model's state, or a ghost variable you add to record history.")
    : null;

  const passed = ref.mapping.filter((m) => m.kind === "constant");
  const constLine = passed.length
    ? h("p.small.muted", "Constants passed through: ", passed.map((m) => (m.implicit ? h("code", m.abstract_name) : h("span", h("code", m.abstract_name), " ← ", h("code", cut(m.tla, 40))))).reduce((acc, x, i) => (i ? [...acc, ", ", x] : [x]), []))
    : null;
  const out = h("div.map-wrap", lead, callout, h("div.map-table-scroll", table), constLine);
  if (mappingMermaid) {
    const det = h("details.tla-toggle", h("summary", "Mapping as a diagram"));
    let done = false;
    det.addEventListener("toggle", () => { if (det.open && !done) { done = true; det.append(createDiagram(mappingMermaid, { title: "refinement mapping" })); } });
    out.append(det);
  }
  return out;
}

/** Compact mapping summary for rule cards, e.g. "11 of 11 variables → NotMappedYet (placeholder)". */
export function mappingSummary(ref) {
  const vars = (ref.mapping || []).filter((m) => m.kind === "variable");
  if (!vars.length) return null;
  const constant = vars.filter((m) => !m.implicit && !(m.impl_variables || []).length);
  const implicit = vars.filter((m) => m.implicit).length;
  if (constant.length) {
    const exprs = [...new Set(constant.map((m) => String(m.tla).trim()))];
    const what = exprs.length === 1 ? exprs[0] : `${exprs.length} fixed values`;
    return { text: `${constant.length} of ${vars.length} variables → ${cut(what, 40)} (placeholder — never changes)`, bad: constant.length === vars.length };
  }
  return { text: `${vars.length} variables mapped${implicit ? ` (${implicit} automatically by name)` : ""}`, bad: false };
}

/** Implementation steps grouped under the abstract step they perform. */
export function correspondenceBlock(ref, { ctx, sevChip, abstractActions, correspondenceMermaid, stepLink }) {
  const title = h("h3", "Which steps do what in the simple spec");
  const corr = ref.correspondence || [];
  const notes = ref.notes || [];
  const step = (n) => (stepLink ? stepLink(n) : refChip("action", n, ctx));
  const known = corr.filter((c) => c.count != null);
  if (!known.length) {
    const reason = notes.length ? notes.join(" ") : corr.length ? "Not computed: the model checker could not count the steps." : "Run the review (with a setup that checks the claim) to see which steps of this model perform which step of the simple spec.";
    return h("div.rv-block", title, h("p.muted", reason));
  }
  const unknown = corr.length - known.length;
  const pos = known.filter((c) => c.count > 0);
  const byAbs = new Map();
  for (const c of pos) {
    const k = c.abstract_action || "";
    if (!byAbs.has(k)) byAbs.set(k, []);
    byAbs.get(k).push(c);
  }
  const order = [...new Set([...(abstractActions || []), ...[...byAbs.keys()].filter((k) => k)])];
  const rows = [];
  for (const a of order) {
    const list = (byAbs.get(a) || []).sort((x, y) => y.count - x.count);
    if (!list.length) continue;
    rows.push(h("tr", h("td.corr-abs", h("code", a)), h("td.corr-arrow", "←"),
      h("td", list.map((c, i) => [i ? ", " : "", step(c.impl_action), h("span.muted", ` (${fmtInt(c.count)})`)]))));
  }
  const table = rows.length ? h("table.corr-table", h("tbody", rows)) : h("p.muted", "No step of this model performs a step of the simple spec.");
  const inv = (byAbs.get("") || []).sort((x, y) => y.count - x.count);
  let invEl = null;
  if (inv.length) {
    const total = inv.reduce((t, c) => t + c.count, 0);
    const names = inv.map((c) => c.impl_action);
    const head = names.slice(0, 6).join(", ") + (names.length > 6 ? ", …" : "");
    invEl = h("details.corr-invisible",
      h("summary", h("strong", "No visible effect"), ` for the simple spec: ${head} (${fmtInt(total)} step${total === 1 ? "" : "s"})`),
      h("p.small.muted", "Internal work (hand-offs, retries, lost messages…): the simple spec's state does not change."),
      h("div.small", inv.map((c, i) => [i ? ", " : "", step(c.impl_action), h("span.muted", ` (${fmtInt(c.count)})`)])));
  }
  const warn = [];
  const performed = new Set(pos.filter((c) => c.abstract_action).map((c) => c.abstract_action));
  const never = new Set([...(ref.abstract_actions_never_matched || []), ...(unknown ? [] : (abstractActions || []).filter((a) => !performed.has(a)))]);
  for (const a of never) warn.push(h("li", sevChip("warning", "Never performed"), " no step of this model ever performs the simple spec's ", h("code", a), ", so this part of the claim is not exercised."));
  for (const v of ref.abstract_variables_never_changing || []) warn.push(h("li", sevChip("warning", "Never changes"), " the simple spec's ", h("code", v), " never changes in this model, so the claim says nothing about it."));
  return h("div.rv-block", title,
    h("p.rv-hint", "Which step of the simple spec each step of this model performs, with how many times it happens over all reachable states."),
    table, invEl,
    unknown ? h("p.small.muted", `${unknown} step pair${unknown === 1 ? "" : "s"} could not be counted (?).`) : null,
    warn.length ? h("ul.gaps", warn) : null,
    notes.length ? notes.map((n) => h("p.small.muted", n)) : null,
    correspondenceMermaid ? (() => {
      const det = h("details.tla-toggle", h("summary", "As a diagram"));
      let done = false;
      det.addEventListener("toggle", () => { if (det.open && !done) { done = true; det.append(createDiagram(correspondenceMermaid, { title: "step correspondence" })); } });
      return det;
    })() : null);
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
