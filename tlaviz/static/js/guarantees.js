// "What is guaranteed about this system": guarantee cards (hero of the Review page),
// "What is NOT guaranteed", and the rules × models matrix (GuaranteeReport, review_types.py).
import { h, clear, basename } from "./util.js";
import { renderProse, renderInlineMarkup, refChip, plainText } from "./prose.js";

export const STRENGTH = {
  broken: { label: "Broken", long: "Broken — a run breaks it", cls: "st-broken", icon: "✖" },
  proved: { label: "Proved", long: "Proved for every size", cls: "st-proved", icon: "✓✓" },
  checked: { label: "Checked", long: "Checked in every state of this setup", cls: "st-checked", icon: "✓" },
  partial: { label: "Partly checked", long: "Partially checked — nothing guaranteed", cls: "st-partial", icon: "◐" },
  unchecked: { label: "Not checked", long: "Not checked", cls: "st-unchecked", icon: "–" },
  not_listed: { label: "not in this setup", long: "This setup does not list this rule", cls: "st-notlisted", icon: "" },
};
const ORDER = ["broken", "proved", "checked", "partial", "unchecked"];
const EVIDENCE_ICON = { proof: "∎", model_check: "✓", partial_check: "◐", violation: "✖", not_run: "…", not_listed: "–" };
export const KIND_LABEL = { invariant: "always true", type: "data shape", property: "over time", refinement: "behaves like a simpler spec" };

export function badge(strength, { short = false } = {}) {
  const s = STRENGTH[strength] || STRENGTH.unchecked;
  return h("span.g-badge", { class: s.cls, title: s.long }, h("span.g-dot", { "aria-hidden": "true" }, s.icon), short ? s.label : s.long);
}

/** Per-model summary line for the sidebar, e.g. "12 ✓ · 1 ✗ · 2 unchecked". */
export function modelSummary(G, cfg) {
  const counts = { ok: 0, broken: 0, partial: 0, unchecked: 0 };
  let any = false;
  for (const row of Object.values(G.matrix || {})) {
    const st = row[cfg];
    if (!st || st === "not_listed") continue;
    any = true;
    if (st === "checked" || st === "proved") counts.ok++;
    else if (st === "broken") counts.broken++;
    else if (st === "partial") counts.partial++;
    else counts.unchecked++;
  }
  if (!any) return null;
  const parts = [];
  if (counts.ok) parts.push(`${counts.ok} ✓`);
  if (counts.broken) parts.push(`${counts.broken} ✗`);
  if (counts.partial) parts.push(`${counts.partial} partial`);
  if (counts.unchecked) parts.push(`${counts.unchecked} unchecked`);
  return { text: parts.join(" · "), bad: counts.broken > 0, ran: counts.ok + counts.broken + counts.partial > 0 };
}

/**
 * opts: {ctx, sevChip, onHover(vars|null), sourceToggle(name), labelOf(cfg), onJump(kind, name)}
 */
export function guaranteesHero(G, opts) { // opts.onCheckSetups(cfgs) runs the model checker on those setups
  const { ctx, onHover, sourceToggle, labelOf, onJump } = opts;
  const counts = {};
  for (const g of G.guarantees || []) counts[g.strength] = (counts[g.strength] || 0) + 1;
  const summary = h("div.g-summary", ORDER.filter((s) => counts[s]).map((s) => h("span.g-count", { class: STRENGTH[s].cls }, h("strong", String(counts[s])), " ", STRENGTH[s].label.toLowerCase())));

  const groups = h("div.g-groups");
  for (const s of ORDER) {
    const list = (G.guarantees || []).filter((g) => g.strength === s);
    if (!list.length) continue;
    const grp = h("div.g-group", { class: STRENGTH[s].cls }, h("div.g-group-head", badge(s), h("span.muted.small", ` ${list.length} rule${list.length === 1 ? "" : "s"}`)));
    for (const g of list) grp.append(card(g));
    groups.append(grp);
  }

  function card(g) {
    const det = h("details.g-card", { class: STRENGTH[g.strength] ? STRENGTH[g.strength].cls : "", id: `rv-g-${String(g.name).replace(/[^\w-]/g, "_")}` });
    const hd = ruleHeader(g.name, { docTitle: g.doc_title, headline: g.rule_headline, statement: g.statement, kind: KIND_LABEL[g.kind], status: badge(g.strength, { short: true }) }, ctx);
    det.append(h("summary",
      h("div.g-card-main",
        hd.title,
        hd.author,
        hd.checks,
        (() => {
          const ms = opts.mappingFor ? opts.mappingFor(g) : null;
          return ms ? h("div.g-mapping", { class: ms.bad ? "bad" : "" }, "Mapping: ", ms.text, " ",
            h("button.linklike.small", { type: "button", onclick: (ev) => { ev.preventDefault(); ev.stopPropagation(); ms.onClick(); } }, "see the mapping ↓")) : null;
        })(),
        h("div.g-meta", h("span.g-evidence-line", g.headline.replace(/\bmodels?\b/g, (m) => (m === "model" ? "setup" : "setups")))))));
    if ((g.weaknesses || []).length) {
      det.append(h("ul.g-weak", g.weaknesses.map((w) => h("li", h("span.g-weak-icon", "!"), renderInlineMarkup(w.text, ctx)))));
    }
    const body = h("div.g-body");
    if (g.doc && g.doc_title && moreThanFirst(g.doc)) body.append(h("p.doc", g.doc, h("span.g-src-tag.author", { title: AUTHOR_TIP }, "author's comment in full · unverified")));
    if (g.statement && !hd.showsTree && (g.statement.children || []).length) body.append(h("div.g-ev-head", "The rule in full"), h("div.g-tree", renderProse(g.statement, ctx)));
    const ev = g.evidence || [];
    const notRun = ev.filter((e) => e.kind === "not_run");
    const notListed = ev.filter((e) => e.kind === "not_listed");
    const named = ev.filter((e) => e.kind !== "not_run" && e.kind !== "not_listed");
    if (ev.length) body.append(h("div.g-ev-head", "Evidence"));
    if (notRun.length) {
      const cfgs = notRun.map((e) => e.source);
      body.append(h("div.g-ev-group.ev-not_run", h("span.g-ev-icon", EVIDENCE_ICON.not_run),
        h("span", `Not run yet in ${notRun.length} setup${notRun.length === 1 ? "" : "s"} (${cfgs.map(labelOf).join(", ")})`),
        opts.onCheckSetups ? h("button.btn.sm", { onclick: (ev2) => { ev2.preventDefault(); opts.onCheckSetups(cfgs); }, title: "Run the model checker on these setups" }, notRun.length === 1 ? "Check it" : "Check them") : null));
    }
    if (notListed.length) {
      body.append(h("div.g-ev-group.ev-not_listed.small.muted", h("span.g-ev-icon", EVIDENCE_ICON.not_listed),
        h("span", `Not checked by: ${notListed.map((e) => labelOf(e.source)).join(", ")}`, h("span.faint", " (these setups do not list this rule)"))));
    }
    if (named.length) {
      body.append(h("ul.g-evidence", named.map((e) => h("li", { class: `ev-${e.kind}` },
        h("span.g-ev-icon", EVIDENCE_ICON[e.kind] || "•"),
        h("div",
          h("div", h("strong", e.kind === "proof" ? `Proof ${e.source}` : `Setup ${labelOf(e.source)}`), e.detail ? ` — ${setupWords(e.detail)}` : ""),
          e.sizes ? h("div.small.muted", "Sizes: ", h("span.mono", e.sizes)) : null,
          (e.scope || []).length ? h("details.g-scope", h("summary.small.muted", `All ${e.scope.length} setting${e.scope.length === 1 ? "" : "s"} of this setup`),
            h("ul.small", e.scope.map((p) => h("li", renderInlineMarkup(p.text, ctx))))) : null,
          e.via ? h("div.small.muted", e.via) : null,
          jumpFor(e))))));
    }
    if ((g.reads || []).length) body.append(h("div.vline", h("span.vlabel", "Looks at"), h("span.chips", g.reads.map((v) => refChip("var", v, ctx)))));
    const src = sourceToggle(g.name);
    if (src) body.append(src);
    det.append(body);
    det.addEventListener("mouseenter", () => onHover && onHover(new Set(g.reads || [])));
    det.addEventListener("mouseleave", () => onHover && onHover(null));
    return det;
  }

  function jumpFor(e) {
    if (!onJump) return null;
    if (opts.canJump && !opts.canJump(e.kind, e)) return null;
    if (e.kind === "proof") return h("button.linklike.small", { onclick: () => onJump("proof", e.source) }, "Show the proof ↓");
    if (e.kind === "violation") return h("button.linklike.small", { onclick: () => onJump("violation", e.source) }, "Show what went wrong ↓");
    return null;
  }

  const empty = !(G.guarantees || []).length
    ? h("p.muted", "This spec states no rules (invariants or properties), so nothing about it is guaranteed.")
    : null;
  return h("section.g-hero", { id: "rv-sec-guarantees", "aria-labelledby": "rv-g-h" },
    h("div.g-hero-head", h("h2", { id: "rv-g-h" }, "What is guaranteed about this system"), summary),
    h("p.rv-hint", "Each rule the spec states, and how strongly it is established: proved for every size, checked in every state of a small setup, only partly checked, broken, or not checked at all. Hover a rule to see which state it looks at."),
    empty, groups);
}

export function notGuaranteed(G, { ctx, sevChip }) {
  const list = G.not_guaranteed || [];
  if (!list.length) return null;
  const LABEL = { unchecked_state: "Unchecked state", unprotected_guard: "Unprotected condition", unnoticed_step: "Unnoticed step", no_liveness: "No “eventually”", unchecked_rule: "Rule not checked", scope: "Small setup" };
  return h("div.g-not",
    h("h3", "What is NOT guaranteed"),
    h("ul.gaps", list.map((n) => h("li", sevChip(n.kind === "scope" || n.kind === "no_liveness" ? "info" : "warning", LABEL[n.kind] || n.kind), " ", renderInlineMarkup(n.text, ctx)))));
}

/** Rules × models matrix with a "Check all models" control. */
export function matrixBlock(G, { labelOf, checkAll, onCheckAll, onCancel, onCellClick }) {
  const models = G.models || [];
  const rules = (G.guarantees || []).map((g) => g.name);
  if (models.length < 2 && !(G.guarantees || []).some((g) => (g.evidence || []).some((e) => e.kind === "proof"))) return null;
  const hasProof = (G.guarantees || []).some((g) => (g.evidence || []).some((e) => e.kind === "proof"));
  const table = h("table.g-matrix");
  table.append(h("thead", h("tr", h("th", "Rule"), models.map((m) => h("th", { title: m }, labelOf(m),
    checkAll && checkAll.current === m ? h("span.spinner.tiny") : null)), hasProof ? h("th", "Proof") : null)));
  const tbody = h("tbody");
  for (const name of rules) {
    const g = G.guarantees.find((x) => x.name === name);
    const row = G.matrix[name] || {};
    const proof = (g.evidence || []).find((e) => e.kind === "proof");
    tbody.append(h("tr",
      h("td.g-rule", h("div.g-rule-name-sm", name), g.doc_title ? h("div.small.muted", cutText(g.doc_title)) : null),
      models.map((m) => {
        const st = row[m] || "unchecked";
        const done = checkAll && (checkAll.completed || []).find((c) => c.cfg === m);
        return h("td.g-cell", { class: (STRENGTH[st] || {}).cls, onclick: () => onCellClick && onCellClick(m), title: `${labelOf(m)}: ${(STRENGTH[st] || {}).long || st}${done ? ` (${done.seconds}s)` : ""}` },
          st === "not_listed" ? h("span.faint", "—") : h("span.g-dot", (STRENGTH[st] || STRENGTH.unchecked).icon),
          st === "partial" && done ? h("span.small.faint", ` ${done.seconds}s`) : null);
      }),
      hasProof ? h("td.g-cell", { class: proof ? STRENGTH.proved.cls : "st-notlisted" }, proof ? h("span.g-dot", "✓✓") : h("span.faint", "—")) : null));
  }
  table.append(tbody);
  const running = checkAll && checkAll.state === "running";
  return h("div.g-matrix-wrap",
    h("div.row", h("h3", "Rules × setups"), h("span.grow"),
      running ? h("span.small.muted", checkAll.progress || "Checking…") : null,
      running ? h("button.btn.sm", { onclick: onCancel }, "Cancel") : h("button.btn.sm.primary", { onclick: onCheckAll, title: "Run the model checker on every setup of this model (each with a time limit)" }, "▶ Check all setups")),
    h("p.rv-hint", "Each column is one setup (.cfg file) of this model. A rule only counts as checked where the model checker explored every state; time-outs show as partly checked."),
    h("div.g-matrix-scroll", table),
    checkAll && checkAll.state === "error" ? h("div.error-box", checkAll.error) : null);
}

const setupWords = (t) => String(t || "").replace(/\bmodels\b/g, "setups").replace(/\bmodel\b(?! checker)/g, "setup");

/** "AtMostOnce" -> "At most once". */
export function humanName(name) {
  const w = String(name).replace(/_/g, " ").replace(/([a-z0-9])([A-Z])/g, "$1 $2").replace(/([A-Z]+)([A-Z][a-z])/g, "$1 $2").trim().split(/\s+/);
  return w.map((x, i) => (i && !/^[A-Z]{2,}$/.test(x) ? x.toLowerCase() : x)).join(" ");
}

const AUTHOR_TIP = "Written by whoever wrote the spec (possibly an AI). Compare it with what the formula actually checks, below.";

/** True when the comment has more than its first sentence (which the card title shows). */
export function moreThanFirst(doc) {
  return String(doc || "").trim().replace(/\s+/g, " ") !== firstSentence(doc);
}

/** First sentence of an author comment. */
export function firstSentence(doc) {
  const t = String(doc || "").trim().replace(/\s+/g, " ");
  const m = /^(.+?[.!?])(\s|$)/.exec(t);
  return m ? m[1] : t;
}

/**
 * Header of a rule card:
 *   title line: the rule NAME (big) + kind tag, status chip on the right;
 *   author line: english.doc_title (server-provided) tagged unverified, omitted when null;
 *   "What the formula actually checks:" box: english.rule_headline or the role-based Prose (always shown).
 * Returns {title, author, checks, showsTree}; showsTree tells whether the full statement is already shown.
 */
export function ruleHeader(name, { docTitle, headline, statement, kind, status }, ctx) {
  let hl = headline ? (typeof headline === "string" ? headline : headline.text) : null;
  // A headline that only spells out the rule's name says nothing about what the formula checks.
  const norm = (t) => String(t || "").toLowerCase().replace(/[^a-z0-9]/g, "");
  if (hl && norm(hl) === norm(name)) hl = null;
  let checksEl;
  let tree = false;
  if (hl) checksEl = h("span.g-checks-text", renderInlineMarkup(hl, ctx));
  else if (statement) { checksEl = renderProse(statement, ctx); tree = true; }
  else checksEl = h("span.muted", "No English explanation available — open the TLA+ below.");
  return {
    title: h("div.g-title-row",
      h("span.g-rule-name", name),
      kind ? h("span.g-kind-tag", kind) : null,
      h("span.grow"),
      status || null),
    author: docTitle ? h("div.g-author", h("span.g-author-text", docTitle),
      h("span.g-src-tag.author", { title: AUTHOR_TIP }, "author's description · unverified")) : null,
    checks: h("div.g-checks", h("div.g-checks-label", "What the formula actually checks:"), checksEl),
    showsTree: tree,
  };
}

function cutText(t) {
  const plain = plainText(t).replace(/`/g, "");
  return plain.length > 90 ? plain.slice(0, 87) + "…" : plain;
}

export { clear, basename };
