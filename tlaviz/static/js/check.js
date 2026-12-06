// "Model check" tab: run TLC as a background job, stream output, show the result and trace.
import { get, post } from "./api.js";
import { h, clear, toast, fmtInt, fmtDuration, basename, isTyping } from "./util.js";
import { renderMarkdown, createDiagram } from "./markdown.js";
import { createTraceViewer } from "./trace.js";

const MARKER_LINE = /^@!@!@(STARTMSG|ENDMSG)[^\n]*@!@!@\s*$/gm;
const PROGRESS_RE = /([\d,]+) states generated(?: \([^)]*\))?, ([\d,]+) distinct states found(?: \([^)]*\))?, ([\d,]+) states left on queue/g;

const STATUS_INFO = {
  ok: { cls: "ok", icon: "✅", title: () => "No errors found" },
  invariant_violated: { cls: "err", icon: "❌", title: (r) => (r.violated ? `Invariant ${r.violated} is violated` : "An invariant is violated") },
  property_violated: { cls: "err", icon: "❌", title: (r) => (r.violated ? `Property ${r.violated} is violated` : "A temporal property (liveness) is violated") },
  deadlock: { cls: "err", icon: "⛔", title: () => "Deadlock reached" },
  assumption_failed: { cls: "err", icon: "❌", title: (r) => (r.violated ? `Assumption ${r.violated} is false` : "An ASSUME is false") },
  error: { cls: "err", icon: "⛔", title: () => "TLC reported an error" },
  parse_error: { cls: "err", icon: "⛔", title: () => "The spec or model does not parse" },
  cancelled: { cls: "warn", icon: "⏹", title: () => "Cancelled" },
  timeout: { cls: "warn", icon: "⏱", title: () => "Timed out (TLC was stopped before finishing)" },
};

export function cleanOutput(text) {
  return text.replace(MARKER_LINE, "").replace(/\n{3,}/g, "\n\n");
}

const num = (s) => Number(String(s).replace(/,/g, ""));

export function createCheck(app, panel) {
  const runs = new Map(); // "spec|cfg" -> run state
  let pollTimer = null;
  const pref = (k, d) => { try { return localStorage.getItem("tlaviz." + k) ?? d; } catch { return d; } };
  const setPref = (k, v) => { try { localStorage.setItem("tlaviz." + k, v); } catch { /* ignore */ } };

  const modelLabel = h("span.mono.small", "");
  const workers = h("input", { type: "number", min: 1, max: 256, value: pref("workers", "1"), title: "TLC worker threads", "aria-label": "Workers", onchange: () => setPref("workers", workers.value) });
  const deadlock = h("input", { type: "checkbox", checked: true, title: "Report deadlocks (states with no successor)" });
  const timeout = h("input", { type: "number", min: 0, placeholder: "none", value: pref("timeout", ""), title: "Kill TLC after this many seconds", "aria-label": "Timeout in seconds", onchange: () => setPref("timeout", timeout.value) });
  const runBtn = h("button.btn.primary", { title: "Run TLC (Ctrl+Enter)", onclick: () => run() }, "▶ Run TLC");
  const cancelBtn = h("button.btn.danger", { onclick: () => cancel(), hidden: true }, "■ Cancel");
  const toolbar = h(
    "div.toolbar",
    h("span.muted.small", "Model:"), modelLabel,
    h("span.sep"),
    h("label.field", "Workers", workers),
    h("label.check.small", deadlock, "Check deadlock"),
    h("label.field", "Timeout (s)", timeout),
    h("span.grow"),
    cancelBtn, runBtn,
  );
  const body = h("div.check-layout");
  panel.append(toolbar, body);

  const key = () => `${app.spec}|${app.cfg || ""}`;

  function badge(state, result) {
    const b = document.getElementById("check-badge");
    if (!state) { b.hidden = true; return; }
    b.hidden = false;
    if (state === "running") { b.className = "tab-badge run"; b.textContent = "running"; return; }
    const ok = result && result.status === "ok";
    b.className = "tab-badge " + (ok ? "ok" : "err");
    b.textContent = ok ? "✓" : result ? "✗" : "!";
  }

  function syncToolbar() {
    modelLabel.textContent = app.cfg ? basename(app.cfg) : "(none — TLC needs a .cfg)";
    const r = runs.get(key());
    const running = r && r.state === "running";
    runBtn.disabled = !app.spec || running;
    cancelBtn.hidden = !running;
    const model = app.ir && app.ir.model;
    if (model && !deadlock.dataset.touched) deadlock.checked = model.check_deadlock !== false;
  }
  deadlock.addEventListener("change", () => { deadlock.dataset.touched = "1"; });

  async function run() {
    if (!app.spec) return;
    const editor = app.views.editor;
    if (editor.dirtyPaths().size && confirm("You have unsaved changes. Save the active file before running TLC?")) await editor.saveActive();
    const params = {
      ...app.specParams(),
      workers: Number(workers.value) || 1,
      deadlock: deadlock.checked,
      timeout: timeout.value ? Number(timeout.value) : undefined,
    };
    const k = key();
    try {
      const { job } = await post("/api/check", params);
      runs.set(k, { job, state: "running", output: "", offset: 0, data: null, started: Date.now(), params });
      badge("running");
      render();
      poll();
    } catch (e) {
      toast(`Could not start TLC: ${e.message}`, "error");
    }
  }

  async function cancel() {
    const r = runs.get(key());
    if (!r) return;
    try {
      await post(`/api/jobs/${r.job}/cancel`, {});
    } catch (e) {
      toast(`Cancel failed: ${e.message}`, "error");
    }
  }

  async function poll() {
    clearTimeout(pollTimer);
    const active = [...runs.entries()].filter(([, r]) => r.state === "running");
    if (!active.length) return;
    for (const [k, r] of active) {
      try {
        const data = await get(`/api/jobs/${r.job}?since=${r.offset}`);
        r.output += data.output;
        r.offset = data.output_length;
        r.elapsed = data.elapsed;
        if (data.state !== "running") {
          r.state = data.state;
          r.data = data;
          if (k === key()) badge(data.state, data.result);
          if (k === key() && !r.quiet) {
            const st = data.result ? data.result.status : data.state;
            toast(`TLC finished: ${(STATUS_INFO[st] || { title: () => st }).title(data.result || {})}`, st === "ok" ? "ok" : "error", 3500);
          }
        }
        if (k === key()) update(r);
      } catch (e) {
        r.state = "error";
        r.data = { error: e.message };
        if (k === key()) render();
      }
    }
    if ([...runs.values()].some((r) => r.state === "running")) pollTimer = setTimeout(poll, 450);
  }

  // Live-updated elements of the current run.
  let live = null;

  function statCard(label) {
    const value = h("div.value", "–");
    return { el: h("div.stat", h("div.label", label), value), value };
  }

  function progressFrom(r) {
    const out = r.output;
    let m, last = null;
    PROGRESS_RE.lastIndex = 0;
    while ((m = PROGRESS_RE.exec(out))) last = m;
    const depth = [...out.matchAll(/Progress\((\d+)\)/g)].pop();
    const finalDepth = /depth of the complete state graph search is (\d+)/.exec(out);
    const total = [...out.matchAll(/with ([\d,]+) total distinct states/g)].pop();
    const init = /Finished computing initial states: ([\d,]+) distinct state/.exec(out);
    const stats = r.data && r.data.result ? r.data.result.stats : null;
    return {
      generated: stats && stats.generated != null ? stats.generated : last ? num(last[1]) : null,
      distinct: stats && stats.distinct != null ? stats.distinct : Math.max(last ? num(last[2]) : 0, total ? num(total[1]) : 0, init ? num(init[1]) : 0) || null,
      queue: stats && stats.left_on_queue != null ? stats.left_on_queue : last ? num(last[3]) : null,
      depth: stats && stats.depth != null ? stats.depth : finalDepth ? +finalDepth[1] : depth ? +depth[1] : null,
    };
  }

  function update(r) {
    if (!live || live.run !== r || r.state !== "running") render();
    else updateLive(r);
  }

  function updateLive(r) {
    const p = progressFrom(r);
    live.generated.value.textContent = fmtInt(p.generated);
    live.distinct.value.textContent = fmtInt(p.distinct);
    live.queue.value.textContent = fmtInt(p.queue);
    live.depth.value.textContent = fmtInt(p.depth);
    live.elapsed.value.textContent = fmtDuration(r.elapsed);
    const atBottom = live.log.scrollHeight - live.log.scrollTop - live.log.clientHeight < 30;
    live.log.textContent = cleanOutput(r.output) || "(waiting for TLC output…)";
    if (atBottom) live.log.scrollTop = live.log.scrollHeight;
  }

  function render() {
    syncToolbar();
    clear(body);
    live = null;
    if (!app.spec) {
      body.append(h("div.empty", h("div.big", "✓"), "Select a spec to model-check it."));
      return;
    }
    const r = runs.get(key());
    if (!r) {
      badge(null);
      body.append(
        h(
          "div.empty",
          h("div.big", "▶"),
          h("div", "Run TLC on ", h("code", basename(app.spec)), app.cfg ? [" with model ", h("code", basename(app.cfg))] : " (no .cfg selected)", "."),
          h("div.small.muted", "Output streams live; invariant violations, deadlocks and liveness counterexamples are shown as an interactive trace."),
          h("button.btn.primary", { onclick: () => run(), disabled: !app.spec }, "▶ Run TLC"),
        ),
      );
      return;
    }
    const cards = { status: statCard("Status"), generated: statCard("States generated"), distinct: statCard("Distinct states"), queue: statCard("Left on queue"), depth: statCard("Depth"), elapsed: statCard("Elapsed") };
    const stats = h("div.stats", Object.values(cards).map((c) => c.el));
    const log = h("pre.log", { tabIndex: 0, "aria-label": "TLC output" });
    live = { run: r, log, ...cards };
    const result = r.data && r.data.result;
    if (r.state === "running") {
      cards.status.value.textContent = "";
      cards.status.value.append(h("span.spinner"), " running");
    } else {
      const st = result ? result.status : r.state;
      cards.status.value.textContent = { ok: "✅ ok", cancelled: "⏹ cancelled", timeout: "⏱ timeout", error: "⛔ error" }[st] || `❌ ${st.replace(/_/g, " ")}`;
    }
    body.append(stats);

    if (r.state !== "running") {
      if (result) {
        const info = STATUS_INFO[result.status] || { cls: "warn", icon: "ℹ️", title: () => result.status };
        body.append(
          h(
            "div.banner",
            { class: info.cls },
            h("span.banner-icon", info.icon),
            h(
              "div.grow",
              h("div.banner-title", info.title(result)),
              result.summary ? h("div", result.summary) : null,
              h("div.small.muted", `${r.params.path}${r.params.cfg ? " · " + basename(r.params.cfg) : ""} · ${r.params.workers} worker(s) · deadlock ${r.params.deadlock ? "on" : "off"}`),
            ),
          ),
        );
        const errText = (result.errors || []).join("\n\n").trim();
        if (errText && (["error", "parse_error", "assumption_failed"].includes(result.status) || errText.includes("\n") || !(result.summary || "").includes(errText))) body.append(h("div.error-box", errText));
        if (result.trace && result.trace.length) {
          const viewer = createTraceViewer(app, result);
          body.append(h("details.section", { open: true }, h("summary", `Counterexample trace · ${result.trace.length} step(s)`), h("div.section-body", { style: { padding: "0" } }, viewer)));
          live.trace = viewer;
        }
        if (r.data.mermaid) {
          const sec = h("details.section", { open: result.trace && result.trace.length <= 40 }, h("summary", "Trace diagram (Mermaid)"));
          const secBody = h("div.section-body");
          sec.append(secBody);
          let rendered = false;
          const renderDiag = () => { if (!rendered && sec.open) { rendered = true; secBody.append(createDiagram(r.data.mermaid, { title: "trace" })); } };
          sec.addEventListener("toggle", renderDiag);
          body.append(sec);
          renderDiag();
        }
        if (r.data.markdown) {
          const md = h("article.md");
          const sec = h("details.section", h("summary", "Report (Markdown)"), h("div.section-body", md));
          let rendered = false;
          sec.addEventListener("toggle", () => { if (!rendered && sec.open) { rendered = true; renderMarkdown(md, r.data.markdown); } });
          body.append(sec);
        }
        if (result.coverage && result.coverage.length) {
          body.append(
            h(
              "details.section",
              h("summary", `Action coverage · ${result.coverage.length}`),
              h(
                "div.section-body",
                h("table.vtable", h("thead", h("tr", h("th", "Action"), h("th", "Location"), h("th", "Distinct"), h("th", "Found"))),
                  h("tbody", result.coverage.map((c) => h("tr", { class: c.found === 0 ? "changed" : "" }, h("td.var", c.action), h("td.small.mono", c.loc), h("td", fmtInt(c.distinct)), h("td", fmtInt(c.found)))))),
              ),
            ),
          );
        }
      } else {
        body.append(h("div.banner.err", h("span.banner-icon", "⛔"), h("div", h("div.banner-title", `Job ${r.state}`), h("div.error-box", (r.data && r.data.error) || "unknown error"))));
      }
    }
    const logSec = h("details.section", { open: r.state === "running" || !result || (result.status !== "ok" && !(result.trace || []).length) }, h("summary", "TLC output"), log);
    body.append(logSec);
    updateLive(r);
  }

  async function reattach() {
    const k = key();
    if (!app.spec || runs.has(k)) return;
    try {
      const { jobs } = await get("/api/jobs");
      const mine = jobs.filter((j) => j.kind === "check" && j.params.path === app.spec && (j.params.cfg || "") === (app.cfg || ""));
      const last = mine[mine.length - 1];
      if (!last || runs.has(k) || k !== key()) return;
      runs.set(k, { job: last.id, state: "running", output: "", offset: 0, data: null, params: last.params, quiet: last.state !== "running" });
      render();
      poll();
    } catch { /* ignore */ }
  }

  app.on("spec", () => { reattach(); render(); const r = runs.get(key()); badge(r ? r.state === "running" ? "running" : r.state : null, r && r.data && r.data.result); });
  app.on("analysis", syncToolbar);
  app.on("notation", () => render());

  render();
  return {
    run,
    onShow() { syncToolbar(); },
    onKey(ev) {
      if ((ev.ctrlKey || ev.metaKey) && ev.key === "Enter") { ev.preventDefault(); run(); return; }
      if (isTyping(ev) || !live || !live.trace) return;
      if (["ArrowDown", "ArrowUp", "j", "k"].includes(ev.key) && !ev.target.closest(".trace-steps")) {
        live.trace.focusSteps();
      }
    },
  };
}
