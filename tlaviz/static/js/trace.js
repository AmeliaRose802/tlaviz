// Counterexample trace viewer (used by the model-check tab).
import { h, clear } from "./util.js";
import { renderVarTable, changedVars } from "./values.js";

const LOC_RE = /line (\d+), col (\d+) to line (\d+), col (\d+) of module (\w+)/;

export function parseTlcLoc(text) {
  const m = LOC_RE.exec(text || "");
  return m ? { line: +m[1], col: +m[2], endLine: +m[3], endCol: +m[4], module: m[5] } : null;
}

export function createTraceViewer(app, result) {
  const trace = result.trace || [];
  const varOrder = app.rootModule ? (app.rootModule.variables || []).map((v) => v.name) : [];
  let selected = 0;
  for (let i = trace.length - 1; i >= 0; i--) if (trace[i].kind === "state") { selected = i; break; }
  let onlyChanged = false;
  const loopTargets = new Set(trace.filter((s) => s.kind === "back_to_state" && s.back_to).map((s) => s.back_to));

  const steps = h("div.trace-steps", { tabIndex: 0, role: "listbox", "aria-label": "Trace steps" });
  const detail = h("div.trace-detail");
  const root = h("div.trace", steps, detail);

  function stateValues(i) {
    for (let j = i; j >= 0; j--) if (trace[j].kind === "state" && Object.keys(trace[j].values || {}).length) return trace[j].values;
    return null;
  }

  function prevStateIndex(i) {
    for (let j = i - 1; j >= 0; j--) if (trace[j].kind === "state") return j;
    return -1;
  }

  function title(s, i) {
    if (s.kind === "back_to_state") return `↩ Back to state ${s.back_to ?? "?"}`;
    if (s.kind === "stuttering") return "⏸ Stuttering";
    if (i === 0 || !s.action) return s.action || "Initial predicate";
    return s.action;
  }

  function renderSteps() {
    clear(steps);
    trace.forEach((s, i) => {
      const special = s.kind !== "state";
      const isLast = i === trace.length - 1 && !special;
      const changed = s.changed && s.changed.length ? s.changed : i > 0 && !special ? changedVars(stateValues(prevStateIndex(i)) || {}, s.values || {}) : [];
      const item = h(
        "div.trace-step",
        {
          role: "option",
          "aria-selected": String(i === selected),
          class: [i === selected ? "selected" : "", special ? "special" : "", isLast && ["invariant_violated", "assumption_failed", "error"].includes(result.status) ? "violation" : "", loopTargets.has(s.index) ? "loop-target" : ""].join(" "),
          onclick: () => select(i),
        },
        h("div.step-head", h("span.step-no", String(s.index)), h("span.step-action", { title: s.action_loc || "" }, title(s, i))),
        changed.length && !special ? h("div.step-chips", changed.slice(0, 6).map((c) => h("span.chip.changed", c)), changed.length > 6 ? h("span.chip", `+${changed.length - 6}`) : null) : null,
      );
      steps.append(item);
    });
  }

  function renderDetail() {
    clear(detail);
    const s = trace[selected];
    if (!s) {
      detail.append(h("div.empty", "No trace."));
      return;
    }
    const loc = parseTlcLoc(s.action_loc);
    const head = h(
      "div.trace-detail-head",
      h("span.title", `State ${s.index}: ${title(s, selected)}`),
      loc ? h("a.loc-link", { href: "#", title: s.action_loc, onclick: (ev) => { ev.preventDefault(); app.openInEditor(app.moduleToPath(loc.module), loc.line, loc.col); } }, `${loc.module}:${loc.line}`) : null,
      h("span.grow"),
      s.kind === "state"
        ? h("label.check.small", h("input", { type: "checkbox", checked: onlyChanged, onchange: (ev) => { onlyChanged = ev.target.checked; renderDetail(); } }), "Only changed")
        : null,
      s.kind === "state" ? h("button.btn.sm", { title: "Continue exploring interactively from this state", onclick: () => app.exploreFrom(s.values, `trace state ${s.index}`) }, "▶ Explore from this state") : null,
    );
    detail.append(head);
    const body = h("div.trace-detail-body");
    if (s.kind === "back_to_state") {
      const target = trace.findIndex((t) => t.index === s.back_to && t.kind === "state");
      body.append(
        h(
          "div.pad",
          h("div.banner.warn", h("span.banner-icon", "⟲"), h("div", h("div.banner-title", "Lasso: the behavior loops back"), h("div", `From state ${trace[selected - 1] ? trace[selected - 1].index : "?"} the next step returns to state ${s.back_to}, repeating forever. This infinite behavior violates the property.`))),
          target >= 0 ? h("button.btn", { onclick: () => select(target) }, `Go to state ${s.back_to}`) : null,
        ),
      );
    } else if (s.kind === "stuttering") {
      body.append(h("div.pad", h("div.banner.warn", h("span.banner-icon", "⏸"), h("div", h("div.banner-title", "Infinite stuttering"), h("div", "The behavior stays in the previous state forever (no further action is taken). This violates the property.")))));
    } else {
      const pi = prevStateIndex(selected);
      body.append(renderVarTable(s.values || {}, { prev: pi >= 0 ? trace[pi].values : null, order: varOrder, onlyChanged }));
    }
    if (s.raw) {
      body.append(h("details.section", { style: { margin: "10px" } }, h("summary", "TLC output for this state"), h("pre.log", s.raw)));
    }
    detail.append(body);
  }

  function select(i) {
    if (i < 0 || i >= trace.length) return;
    selected = i;
    for (const [j, el] of [...steps.children].entries()) {
      el.classList.toggle("selected", j === i);
      el.setAttribute("aria-selected", String(j === i));
    }
    const el = steps.children[i];
    if (el) el.scrollIntoView({ block: "nearest" });
    renderDetail();
  }

  steps.addEventListener("keydown", (ev) => {
    if (ev.key === "ArrowDown" || ev.key === "j") select(selected + 1);
    else if (ev.key === "ArrowUp" || ev.key === "k") select(selected - 1);
    else if (ev.key === "Home") select(0);
    else if (ev.key === "End") select(trace.length - 1);
    else return;
    ev.preventDefault();
  });

  renderSteps();
  renderDetail();
  root.select = select;
  root.focusSteps = () => steps.focus();
  return root;
}
