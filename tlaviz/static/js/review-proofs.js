// Review page: "Can you trust this result?" checklist, proofs (TLAPS), inductiveness
// (CTIs) and mutation testing.  Pure rendering over the ReviewReport / static review
// payloads; `env` provides shared helpers from review.js.
import { h, clear, fmtInt } from "./util.js";
import { renderVarTable } from "./values.js";
import { renderProse, renderInlineMarkup, highlightTla, refChip, plainText } from "./prose.js";
import { scrollToEl } from "./markdown.js";

const VERDICT = {
  ok: { icon: "✓", cls: "sev-ok", label: "Yes" },
  warning: { icon: "!", cls: "sev-warning", label: "Check" },
  error: { icon: "✖", cls: "sev-error", label: "No" },
  unknown: { icon: "?", cls: "sev-unknown", label: "Unknown" },
  info: { icon: "i", cls: "sev-info", label: "Note" },
};

export const TRUST_QUESTIONS = [
  ["claim", "What exactly was checked, and by which tool?"],
  ["finished", "Did the check actually finish?"],
  ["vacuity", "Could the checks pass without really testing anything?"],
  ["meaning", "Do the rules really say what their names and comments claim?"],
  ["proof", "Does the proof take shortcuts (skipped steps, assumed facts)?"],
  ["model_vs_code", "Does a correct model mean the real code is correct?"],
  ["fairness", "What does “eventually” rely on (fairness assumptions)?"],
];
// Question 8 only applies when the model claims to behave like a simpler spec (added by review.js).

const TRUST_TARGET = {
  claim: "rules", finished: "verdict", vacuity: "mutations", meaning: "rules",
  proof: "proofs", model_vs_code: "gaps", fairness: "rules", refinement: "refine",
};

const PROOF_STATUS = {
  proved: ["ok", "Proved by TLAPS"],
  trivial: ["ok", "Trivially true"],
  failed: ["error", "Proof failed"],
  partial: ["warning", "Partly proved"],
  omitted: ["warning", "Proof skipped (OMITTED)"],
  not_run: [null, "Not checked by TLAPS yet"],
  unknown: [null, "Status unknown"],
};

function vdot(verdict) {
  const v = VERDICT[verdict] || VERDICT.unknown;
  return h("span.sev-dot", { class: v.cls, "aria-label": v.label }, v.icon);
}

export function createProofViews(env) {
  const { ctx, sevChip, storyTimeline, sections, section, domId, getStatic, actionNames, actionBody, stepLink } = env;

  // -- trust checklist -------------------------------------------------------------------

  function trustPanel(report, running, extra = []) {
    const answers = new Map(((report && report.trust) || []).map((q) => [q.id, q]));
    for (const q of extra) if (q && !answers.has(q.id)) answers.set(q.id, q);
    const ids = [...TRUST_QUESTIONS.map(([id]) => id), ...[...answers.keys()].filter((id) => !TRUST_QUESTIONS.some(([q]) => q === id))];
    const ul = h("ul.trust-list");
    for (const id of ids) {
      const q = answers.get(id);
      const text = q ? q.question : (TRUST_QUESTIONS.find(([x]) => x === id) || [id, id])[1];
      const verdict = q ? q.verdict : "unknown";
      const det = h(
        "details.trust-item",
        { class: (VERDICT[verdict] || VERDICT.unknown).cls, "data-q": id },
        h("summary", vdot(verdict), h("span.trust-q", text), h("span.trust-short", q ? shortAnswer(q.answer) : running ? "checking…" : "run the review to answer")),
        h(
          "div.trust-answer",
          q ? renderInlineMarkup(q.answer, ctx) : h("span.muted", running ? "The review is still running." : "Not answered yet: press “Run review”."),
          h("div.row", evidenceButtons(q, id)),
        ),
      );
      ul.append(h("li", det));
    }
    const answered = [...answers.values()];
    const bad = answered.filter((q) => q.verdict === "error").length;
    const warn = answered.filter((q) => q.verdict === "warning").length;
    const head = h("div.trust-head", h("h2", "Can you trust this result?"),
      h("span.trust-sub", answered.length
        ? `${bad ? `${bad} red flag${bad === 1 ? "" : "s"}` : "No red flags"}${warn ? `, ${warn} thing${warn === 1 ? "" : "s"} to double-check` : ""}. Expand a question to see the evidence.`
        : "Seven questions to ask before believing “all checks pass”."));
    const el = h("section.trust", { id: "rv-sec-trust", "aria-labelledby": "rv-trust-h" }, head, ul);
    head.querySelector("h2").id = "rv-trust-h";
    return el;
  }

  function shortAnswer(answer) {
    const plain = plainText(answer).replace(/`/g, "");
    const first = plain.split(/(?<=[.!?])\s/)[0];
    return first.length > 110 ? first.slice(0, 107) + "…" : first;
  }

  function evidenceButtons(q, id) {
    const out = [];
    const target = TRUST_TARGET[id];
    if (target) {
      out.push(h("button.btn.sm", {
        onclick: () => {
          const el = target === "verdict" ? document.querySelector(".verdict") : sections[target] || document.getElementById(`rv-sec-${target}`);
          if (el) scrollToEl(el);
        },
      }, "See the evidence ↓"));
    }
    for (const fid of (q && q.finding_ids) || []) {
      out.push(h("button.btn.sm.ghost", {
        title: `Finding ${fid}`,
        onclick: () => {
          const item = [...document.querySelectorAll(".check-item")].find((d) => d.dataset.fid === fid);
          if (item) { item.open = true; scrollToEl(item); }
        },
      }, "Related finding"));
    }
    return out;
  }

  // -- proofs -----------------------------------------------------------------------------

  function statusChip(status) {
    const [sev, text] = PROOF_STATUS[status] || PROOF_STATUS.unknown;
    return sev ? sevChip(sev, text) : h("span.status-pending", text);
  }

  const SHAPE_TEXT = {
    spec_implies_always: "Claims the rule holds in every state of every run — for any size, not just the small model.",
    init_implies: "Base case: the starting state satisfies the invariant.",
    inductive_step: "Inductive step: if the invariant holds before any step, it still holds after it.",
    implication: "An “if … then …” fact used by other proofs.",
  };

  function explainer(rep) {
    const by = (shape) => rep.theorems.find((t) => t.shape === shape);
    const base = by("init_implies"), stepT = by("inductive_step"), all = by("spec_implies_always");
    if (!all && !(base && stepT)) return null;
    const ind = stepT && stepT.invariant_name ? stepT.invariant_name : rep.inductive_invariants[0];
    const part = (n, title, t, text) => h("li.ex-part", h("div.ex-num", String(n)),
      h("div", h("div.ex-title", title, t ? [" ", h("button.chip-ref.ref-def", { onclick: () => { const el = document.getElementById(domId("thm", t.name)); if (el) scrollToEl(el); } }, t.name || t.kind), " ", statusChip(t.status)] : h("span.muted.small", " (no such theorem)")),
        h("div.small.muted", text)));
    return h("div.proof-explainer",
      h("div.ex-head", "How this proof works"),
      h("ol.ex-parts",
        part(1, "It starts true", base, `The initial state satisfies ${ind || "the invariant"}.`),
        part(2, "Every step keeps it true", stepT, `If ${ind || "the invariant"} holds, it still holds after any allowed step. Unlike the model checker, this covers states of any size.`),
        part(3, "Therefore it is always true", all, all && all.invariant_name ? `So ${all.invariant_name} holds in every reachable state, for every size of the system.` : "So the property holds in every reachable state.")));
  }

  function outline(step, depth = 0) {
    if (!step) return null;
    const st = step.status;
    const cls = st === "failed" ? "pf-failed" : st === "proved" || st === "trivial" ? "pf-proved" : st === "omitted" || step.kind === "omitted" ? "pf-omitted" : "";
    const caseStep = step.kind === "case" ? caseAction(step) : null;
    const head = h("div.pf-head",
      step.label ? h("span.pf-label", step.label) : null,
      h("span.pf-kind", step.kind.toUpperCase()),
      caseStep && stepLink ? h("span", "Case: ", stepLink(caseStep)) : null,
      step.statement ? renderProse(step.statement, ctx) : step.tla ? highlightTla(step.tla.split("\n")[0].slice(0, 160), { inline: true }) : null,
      step.kind === "omitted" ? sevChip("warning", "skipped — escape hatch") : null,
      st ? h("span.pf-status", { class: cls }, st) : null);
    const facts = (step.uses || []).length || (step.defs || []).length
      ? h("div.pf-facts", (step.uses || []).length ? ["using ", ...step.uses.map((u) => h("code", u))] : null, (step.defs || []).length ? [" expanding ", ...step.defs.map((d) => refChip("def", d, ctx))] : null)
      : null;
    const kids = step.children || [];
    if (!kids.length) return h("div.pf-node", { class: cls }, head, facts);
    return h("details.pf-node", { class: cls, open: depth < 1 || cls === "pf-failed" }, h("summary", head), facts,
      h("div.pf-kids", kids.map((c) => outline(c, depth + 1))));
  }

  /** The step a "CASE Freeze" / "CASE \E v \in Values : Write(v)" proof step is about, when it names one. */
  function caseAction(step) {
    const names = (actionNames ? actionNames() : []).sort((a, b) => b.length - a.length);
    const text = String(step.tla || "").replace(/^\s*CASE\s+/, "");
    return names.find((n) => new RegExp(`(^|[^A-Za-z0-9_])${n}([^A-Za-z0-9_]|$)`).test(text)) || null;
  }

  // -- what a theorem statement refers to, expanded inline -------------------------------

  const mentions = (t, name) => new RegExp(`(^|[^A-Za-z0-9_!])${name}([^A-Za-z0-9_]|$)`).test(`${t.tla || ""} ${t.statement ? t.statement.text : ""}`);

  function startingState(S) {
    const vars = Object.values((S && S.variables) || {});
    if (!vars.length) return null;
    return h("details.thm-ref", { open: true }, h("summary", "The starting state (", h("code", "Init"), ")"),
      h("ul.thm-list", vars.map((v) => h("li", h("code.vn", v.name), ": ", v.initial ? renderProse(v.initial, ctx) : h("span.muted", "not determined by the analysis")))));
  }

  function invariantParts(S, rep, name, target) {
    const conj = (S && ((S.proof_conjuncts || {})[name] || (S.conjuncts || {})[name])) || null;
    const isInd = rep.inductive_invariants.includes(name);
    const title = h("summary", isInd ? "What " : "What ", h("code", name), isInd ? " says (the invariant the proof uses)" : " says");
    if (!conj || !conj.length) {
      const p = S && S.definitions ? S.definitions[name] : null;
      return p ? h("details.thm-ref", { open: true }, title, renderProse(p, ctx)) : null;
    }
    return h("details.thm-ref", { open: true }, title,
      h("ol.thm-list", conj.map((c) => {
        const t = String(c.tla || "").trim();
        let tag = null;
        if (isInd) {
          if (target && t === target) tag = h("span.chip.small.accent", "the rule being proved");
          else if (/^TypeOK$/.test(t)) tag = h("span.chip.small", "types");
          else tag = h("span.chip.small.extra-fact", "extra fact the proof needed");
        }
        return h("li", c.prose ? renderProse(c.prose, ctx) : highlightTla(t, { inline: true }), tag ? [" ", tag] : null);
      })));
  }

  function stepsCovered() {
    const names = actionNames ? actionNames() : [];
    if (!names.length) return null;
    return h("details.thm-ref", h("summary", `The steps covered (`, h("code", "[Next]_vars"), `: any of these ${names.length} steps, or a step that changes nothing)`),
      h("ul.thm-list", names.map((n) => h("li", h("details.thm-step", h("summary", stepLink ? stepLink(n) : n), actionBody ? actionBody(n, { compact: true }) : null)))));
  }

  function theoremRefs(t, rep) {
    const S = getStatic ? getStatic() : null;
    if (!S) return null;
    const out = [];
    const target = (rep.theorems.find((x) => x.shape === "spec_implies_always") || {}).invariant_name || null;
    if (mentions(t, "Init") || t.shape === "init_implies") out.push(startingState(S));
    const invs = [...new Set([t.invariant_name, ...rep.inductive_invariants.filter((n) => mentions(t, n)), target && mentions(t, target) ? target : null].filter(Boolean))];
    for (const n of invs) out.push(invariantParts(S, rep, n, target));
    if (mentions(t, "Next") || t.shape === "inductive_step") out.push(stepsCovered());
    if ((t.spec_name && mentions(t, t.spec_name)) || t.shape === "spec_implies_always") {
      out.push(h("p.thm-spec", h("code", t.spec_name || "Spec"), " = the system starting in the starting state and then taking only the steps of ", h("code", "Next"), " (one at a time, or none)."));
      if (!out.some((x) => x && x.classList && x.textContent.startsWith("The steps covered"))) out.push(stepsCovered());
    }
    const items = out.filter(Boolean);
    return items.length ? h("div.thm-refs", h("div.thm-refs-head", "What this statement refers to"), items) : null;
  }

  function theoremCard(t, rep) {
    const card = theoremCardEl(t, rep);
    if (env.decorateTheorem && t.name && rep && rep.rel_path) env.decorateTheorem(card, t.name, rep.rel_path);
    return card;
  }

  function theoremCardEl(t, rep) {
    const tla = t.tla ? h("details.tla-toggle", h("summary", "Show TLA+"), highlightTla(t.tla)) : null;
    return h("article.rule-card.thm-card", { id: domId("thm", t.name || t.kind), class: t.status === "failed" ? "st-error" : t.status === "proved" ? "st-ok" : t.omitted ? "st-warning" : "" },
      h("div.rule-head", h("span.kind-badge", t.kind), h("h4", t.name || "(unnamed)"), h("span.grow"), statusChip(t.status || (t.omitted ? "omitted" : "not_run"))),
      t.statement ? h("div.rule-body", renderProse(t.statement, ctx)) : null,
      t.shape && SHAPE_TEXT[t.shape] ? h("p.rv-hint", SHAPE_TEXT[t.shape]) : null,
      rep ? theoremRefs(t, rep) : null,
      !t.has_proof ? h("p.warn-text", "No proof is given for this statement — it is simply asserted.") : null,
      t.omitted ? h("p.warn-text", "Part of this proof is skipped with OMITTED, so it is not fully checked.") : null,
      t.proof ? h("details.tla-toggle", { open: t.status === "failed" }, h("summary", "Proof outline"), h("div.pf-tree", outline(t.proof))) : null,
      tla);
  }

  function escapeHatches(rep) {
    const items = [];
    for (const a of rep.axioms || []) items.push(h("li", sevChip("warning", "Axiom"), " ", highlightTla(a, { inline: true }), " — assumed true without proof."));
    for (const a of rep.assumptions || []) items.push(h("li", sevChip("info", "Assumption"), " ", renderProse(a, ctx)));
    for (const t of rep.theorems) if (t.omitted) items.push(h("li", sevChip("warning", "Skipped"), " ", t.name || t.kind, " has OMITTED steps."));
    for (const t of rep.theorems) if (!t.has_proof) items.push(h("li", sevChip("warning", "No proof"), " ", t.name || t.kind, " is stated without any proof."));
    if (!items.length) return h("p.small", sevChip("ok", "None"), " No axioms, assumptions or skipped steps.");
    return h("ul.gaps", items);
  }

  function indInvBlock(name, conj) {
    if (!conj || !conj.length) return null;
    return h("div.rv-block",
      h("h4.sub", "Extra facts the proof needed (", h("code", name), ")"),
      h("p.rv-hint", "A rule usually cannot be proved one step at a time on its own. The proof strengthens it with these facts; each must hold at the start and survive every step."),
      h("ol.conj-list", conj.map((c) => h("li", c.prose ? renderProse(c.prose, ctx) : highlightTla(c.tla, { inline: true })))));
  }

  function obligationsBlock(rep) {
    if (!rep.tlapm_ran && !(rep.obligations || []).length) return null;
    const counts = {};
    for (const o of rep.obligations || []) counts[o.status] = (counts[o.status] || 0) + 1;
    const failed = (rep.obligations || []).filter((o) => o.status === "failed");
    return h("div.rv-block",
      h("h4.sub", "TLAPS result"),
      h("p", rep.tlapm_summary ? h("code", rep.tlapm_summary) : null, " ",
        Object.entries(counts).map(([k, v]) => h("span.cov-chip", `${v} ${k}`))),
      failed.length ? h("ul.gaps", failed.map((o) => h("li", sevChip("error", "Failed"), " ", o.step ? h("code", o.step) : null, o.loc ? h("span.small.muted", ` line ${o.loc.line}`) : null, o.message ? h("pre.log", o.message) : null))) : null,
      rep.tlapm_output ? h("details.tla-toggle", h("summary", "Raw TLAPS output"), h("pre.log", rep.tlapm_output)) : null);
  }

  function ctiBlock(res) {
    if (res.inductive === true) {
      return h("div.cti.ok", sevChip("ok", "Inductive"), " ", refChip("def", res.invariant, ctx),
        ` holds after every step from every state satisfying it${res.states_checked != null ? ` (${fmtInt(res.states_checked)} states checked, model sizes only)` : ""}. It is a good candidate for a proof by induction as-is.`);
    }
    if (res.inductive === null || res.inductive === undefined) {
      return h("div.cti", sevChip("info", "Unknown"), " Could not determine whether ", refChip("def", res.invariant, ctx), " is inductive.", res.note ? h("div.small.muted", res.note) : null);
    }
    const [before, after] = res.cti || [];
    return h("div.cti.bad",
      h("div", sevChip("warning", "Not inductive"), " ", refChip("def", res.invariant, ctx), " is not preserved by every step on its own."),
      h("p.rv-hint", "Below is a counterexample to induction: a “before” state that satisfies the rule — usually one the system can never actually reach — and a step that breaks it. This is not a bug in the design; it means a proof needs extra facts that rule out the “before” state."),
      before && after ? h("div.cti-pair",
        h("div.cti-step", "Step taken: ", res.cti_action ? refChip("action", res.cti_action, ctx) : h("span.muted", "unknown")),
        renderVarTable(after.values || {}, { prev: before.values || {}, onlyChanged: false, showPrev: true })) : null,
      res.note ? h("div.small.muted", res.note) : null);
  }

  /**
   * proofs: ProofReport[]; inductiveness: InductivenessResult[]; conjuncts: {ind: [..]}
   * onCheck(rep) starts tlapm for one module; checking: Map module -> {state, progress}
   */
  function proofsSection(proofs, inductiveness, conjuncts, { onCheck, checking, tlapmAvailable }) {
    if (!proofs.length && !inductiveness.length) return null;
    const body = [];
    for (const rep of proofs) {
      const run = checking.get(rep.module);
      const box = h("div.proof-module",
        h("div.rule-head", h("h3", "Proof module ", h("code", rep.module)), h("span.grow"),
          onCheck ? h("button.btn.sm", { disabled: run && run.state === "running", onclick: () => onCheck(rep), title: "Run the TLAPS proof checker on this module (uses cached results for unchanged steps)" }, run && run.state === "running" ? "Checking…" : rep.tlapm_ran ? "↻ Re-check with TLAPS" : "▶ Check proof with TLAPS") : null),
        rep.rel_path ? h("p.small.muted", rep.rel_path) : null,
        run && run.state === "running" ? h("div.loading-overlay", h("span.spinner"), run.progress[run.progress.length - 1] || "Starting TLAPS…") : null,
        run && run.state === "error" ? h("div.error-box", run.error) : null,
        explainer(rep),
        h("div.rule-list", rep.theorems.map((t) => theoremCard(t, rep))),
        ...rep.inductive_invariants.map((n) => indInvBlock(n, conjuncts[n])),
        h("div.rv-block", h("h4.sub", "What the proof takes for granted"), escapeHatches(rep)),
        obligationsBlock(rep));
      body.push(box);
    }
    if (inductiveness.length) {
      body.push(h("div.rv-block", h("h3", "Could the rules be proved by induction?"),
        h("p.rv-hint", "Checked with the model checker on the small model: start from every state where the rule holds (reachable or not) and take one step."),
        h("div.rule-list", inductiveness.map(ctiBlock))));
    }
    return section("proofs", "Proofs", proofs.length
      ? "A proof covers every size of the system, unlike the model checker. Check what is proved, and what is assumed."
      : "No TLAPS proof was found for this spec.", ...body);
  }

  // -- mutations ---------------------------------------------------------------------------

  function mutationsSection(mutations) {
    if (!mutations || !mutations.length) return null;
    const caught = mutations.filter((m) => m.caught === true).length;
    const missed = mutations.filter((m) => m.caught === false).length;
    const rows = mutations.map((m) => {
      const res = m.caught === true ? sevChip("ok", `Caught by ${m.caught_by || "a check"}`)
        : m.caught === false ? sevChip("warning", "Not noticed") : h("span.status-pending", "Did not finish");
      const det = h("details.mut-row", { class: m.caught === false ? "missed" : m.caught ? "caught" : "" },
        h("summary", h("span.mut-kind", m.kind === "drop_action" ? "Disabled step" : "Removed condition"), h("span.mut-desc", renderProse(m.description, ctx)), m.action && stepLink ? h("span.small", "in ", stepLink(m.action)) : null, h("span.grow"), res),
        h("div.mut-body",
          m.caught === false ? h("p", "If this bug existed in the design, none of the checked rules would fail. Either the change is harmless, or a rule is missing.") : null,
          m.tla ? h("div", h("div.small.muted", "Removed TLA+:"), highlightTla(m.tla)) : null,
          m.note ? h("p.small.muted", m.note) : null,
          m.trace && m.trace.length ? h("div", h("div.small.muted", `How ${m.caught_by || "the check"} catches it:`), storyTimeline(m.trace, null)) : null));
      return det;
    });
    return section("mutations", "Would the checks notice a bug?",
      `We planted ${mutations.length} small bug${mutations.length === 1 ? "" : "s"} in a copy of the spec and re-ran the model checker: ${caught} caught${missed ? `, ${missed} not noticed` : ""}.`,
      h("div.mut-list", rows));
  }

  // -- fairness ----------------------------------------------------------------------------

  function fairnessBlock(ir, definitions) {
    if (!ir || !ir.modules) return null;
    const defs = Object.values(ir.modules).flatMap((m) => m.definitions || []);
    const fair = defs.filter((d) => (d.roles || []).includes("fairness"));
    const snippets = [];
    for (const d of defs.filter((x) => (x.roles || []).includes("spec"))) {
      for (const m of String(d.source || "").matchAll(/\b(WF|SF)_[\w<>, ]+?\(([^()]|\([^()]*\))*\)/g)) snippets.push(m[0]);
    }
    if (!fair.length && !snippets.length) {
      return h("div.rv-block", h("h4.sub", "Fairness assumptions"), h("p", sevChip("info", "None"), " The spec assumes no fairness: nothing forces any step to ever happen, so “eventually” properties can only hold if they cannot be avoided."));
    }
    const items = [];
    for (const d of fair) items.push(h("li", refChip("def", d.name, ctx), " ", definitions && definitions[d.name] ? renderProse(definitions[d.name], ctx) : highlightTla(d.body_source || d.source, { inline: true })));
    for (const sn of [...new Set(snippets)]) {
      const strong = sn.startsWith("SF");
      items.push(h("li", highlightTla(sn, { inline: true }), " — ", strong
        ? "strong fairness: if this step becomes possible again and again, it eventually happens."
        : "weak fairness: if this step stays possible without interruption, it eventually happens."));
    }
    return h("div.rv-block", h("h4.sub", "Fairness assumptions"),
      h("p.rv-hint", "“Eventually” properties rely on these. Real systems must actually guarantee them (e.g. retries, a fair scheduler); otherwise the liveness result does not carry over."),
      h("ul.gaps", items));
  }

  return { trustPanel, proofsSection, mutationsSection, fairnessBlock };
}

export { clear };
