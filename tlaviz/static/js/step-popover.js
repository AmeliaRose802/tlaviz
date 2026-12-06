// Shared "what is this step?" popover.  Every step (action) name in the UI should be shown
// with stepLink(name) (or a {{action:X}} chip, which is enhanced automatically) so hovering
// or clicking it explains the step in plain English.
//
// API (also used by graph.js):
//   setStepContext({ actions, definitions?, docs?, ctx?, onGoToCard? })
//       actions:     {name: ActionSummary json}   (from /api/review/static "actions")
//       docs:        {name: author comment}      (optional; shown as "author's comment - not checked")
//       ctx:         prose ctx for nested {{var:..}} / {{def:..}} chips (optional)
//       onGoToCard:  (name) => void              (optional; adds a "Go to its card" button)
//   stepLink(name, { label?, className? }) -> <button> that shows the popover on hover (after
//       a short delay) and on click / Enter.
//   openStepPopover(anchorEl, name)            -> open the popover programmatically.
//   knownStep(name) -> boolean                 -> whether a summary is available for name.
//   enhanceStepTexts(rootEl)                   -> make step names inside an SVG (e.g. a Mermaid
//       sequence diagram) clickable.
import { h } from "./util.js";
import { renderProse, openPopover, registerChipEnhancer } from "./prose.js";

let C = { actions: {}, docs: {}, ctx: {}, onGoToCard: null };

const base = (name) => String(name || "").replace(/\(.*$/s, "").trim();

export function setStepContext(next) {
  C = { actions: {}, docs: {}, ctx: {}, onGoToCard: null, ...next };
}

export function knownStep(name) {
  return !!(C.actions && C.actions[base(name)]);
}

function body(name) {
  const a = C.actions[base(name)];
  const box = h("div.step-pop");
  if (!a) {
    box.append(h("p.muted", Object.keys(C.actions || {}).length ? "No plain-English summary is available for this step." : "The step summaries are still loading — try again in a moment."));
    return box;
  }
  if (a.summary) box.append(h("div.act-summary", renderProse(a.summary, C.ctx)));
  const row = (label, cls, items, empty) => h("div.wt-row", h("div.wt-label", { class: cls }, label),
    h("div.wt-items", items && items.length ? items : h("span.muted", empty)));
  if ((a.quantifiers || []).length) box.append(row("For", "", a.quantifiers.map((q) => renderProse(q, C.ctx)), ""));
  box.append(row("When", "when", (a.when || []).map((p) => renderProse(p, C.ctx)), "always allowed (no conditions)"));
  const then = [...(a.then || []).map((e) => renderProse(e.prose, C.ctx)), ...(a.other || []).map((p) => renderProse(p, C.ctx))];
  box.append(row("Then", "then", then, "nothing changes"));
  if ((a.unchanged || []).length) box.append(h("p.small.muted", `Leaves ${a.unchanged.length} other variable${a.unchanged.length === 1 ? "" : "s"} unchanged.`));
  const doc = (C.docs && C.docs[base(name)]) || null;
  if (doc) box.append(h("p.doc", doc, h("span.small.muted", "  (author's comment — not checked)")));
  if (a.uncertain) box.append(h("p.warn-text.small", "Parts of this step could not be fully analysed; check the TLA+."));
  if (C.onGoToCard) box.append(h("div.row", h("button.btn.sm", { onclick: () => { document.querySelector(".popover .btn[aria-label=Close]")?.click(); C.onGoToCard(base(name)); } }, "Go to its card ↓")));
  return box;
}

export function openStepPopover(anchor, name) {
  openPopover(anchor, `Step “${base(name)}”`, () => body(name));
}

let hoverTimer = null;
function attachHover(el, name) {
  el.addEventListener("mouseenter", () => {
    clearTimeout(hoverTimer);
    hoverTimer = setTimeout(() => { if (el.matches(":hover")) openStepPopover(el, name); }, 450);
  });
  el.addEventListener("mouseleave", () => clearTimeout(hoverTimer));
}

export function stepLink(name, { label, className = "" } = {}) {
  const el = h("button.step-link", { type: "button", class: className, title: `What does “${base(name)}” do?` }, label || name);
  el.addEventListener("click", (ev) => { ev.preventDefault(); ev.stopPropagation(); openStepPopover(el, name); });
  attachHover(el, name);
  return el;
}

/** Make step names in an SVG (Mermaid sequence/flow diagrams) explain themselves on click. */
export function enhanceStepTexts(root) {
  const names = Object.keys(C.actions || {}).sort((a, b) => b.length - a.length);
  if (!names.length || !root) return;
  for (const t of root.querySelectorAll("text, .messageText, .nodeLabel, span")) {
    if (t.dataset && t.dataset.stepLinked) continue;
    const txt = t.textContent || "";
    const hit = names.find((n) => new RegExp(`(^|[^A-Za-z0-9_])${n}([^A-Za-z0-9_]|$)`).test(txt));
    if (!hit) continue;
    if (t.dataset) t.dataset.stepLinked = "1";
    t.style.cursor = "help";
    t.classList.add("step-svg-link");
    t.addEventListener("click", (ev) => { ev.stopPropagation(); openStepPopover(t, hit); });
  }
}

// {{action:X}} chips everywhere get the hover explanation too.
registerChipEnhancer("action", (chip, name) => attachHover(chip, name));
