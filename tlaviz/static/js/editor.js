// "Editor" tab: CodeMirror buffers for .tla / .cfg files with save, diagnostics and PlusCal translation.
/* global CodeMirror */
import { get, post, put } from "./api.js";
import { h, clear, toast, basename, dirname, setStatus } from "./util.js";

const MODES = { tla: "tlaplus", cfg: "tlacfg" };

export function createEditor(app, panel) {
  const buffers = new Map(); // path -> {path, doc, mtime, cleanGen, marks: []}
  let active = null;
  let diagnostics = []; // [{...diag, path}]
  let pcalMessages = [];

  const fileLabel = h("span.mono.small.muted", "");
  const stateLabel = h("span.small", "");
  const saveBtn = h("button.btn.primary", { title: "Save (Ctrl+S)", onclick: () => saveActive() }, "Save");
  const revertBtn = h("button.btn", { title: "Discard unsaved changes", onclick: () => revert() }, "↶ Revert");
  const pcalBtn = h("button.btn", { title: "Run the PlusCal translator on this file (saves first)", onclick: () => translate(), hidden: true }, "⚙ Translate PlusCal");
  const checkBtn = h("button.btn", { title: "Save and run TLC", onclick: async () => { if (await saveActive()) { app.setTab("check"); app.views.check.run(); } } }, "▶ Save & check");
  const commentBtn = h("button.btn", { title: "Select lines, then comment on them (the agent editing the spec can read and reply)", onclick: () => commentOnLines(), disabled: true }, "💬 Comment on lines");
  const toolbar = h("div.toolbar", fileLabel, stateLabel, h("span.grow"), commentBtn, pcalBtn, revertBtn, checkBtn, saveBtn);
  const tabs = h("div.buffer-tabs", { role: "tablist", "aria-label": "Open files" });
  const cmHost = h("div.editor-cm");
  const pcalOut = h("pre.pcal-output", { hidden: true });
  const diagHead = h("div.diag-panel-head", "Problems");
  const diagList = h("div");
  const diagPanel = h("div.diag-panel", { hidden: true }, diagHead, diagList);
  const empty = h("div.empty", h("div.big", "✎"), h("div", "Select a file in the sidebar to edit it."));
  const main = h("div.editor-main", cmHost, pcalOut, diagPanel);
  const wrap = h("div.editor-wrap", toolbar, tabs, main);
  panel.append(wrap, empty);
  wrap.hidden = true;

  const cm = CodeMirror(cmHost, {
    lineNumbers: true,
    theme: "tlaviz",
    indentUnit: 2,
    tabSize: 4,
    indentWithTabs: false,
    matchBrackets: true,
    autoCloseBrackets: { pairs: '()[]{}""', explode: "[]{}" },
    styleActiveLine: true,
    gutters: ["diag-gutter", "comment-gutter", "CodeMirror-linenumbers"],
    extraKeys: {
      "Ctrl-/": "toggleComment",
      "Cmd-/": "toggleComment",
      Tab: (c) => (c.somethingSelected() ? c.indentSelection("add") : c.replaceSelection("  ", "end")),
      "Shift-Tab": (c) => c.indentSelection("subtract"),
    },
    value: "",
  });
  cm.on("gutterClick", (_cm, line, gutter) => {
    if (gutter !== "diag-gutter") return;
    const d = diagnostics.find((x) => x.path === active && x.line - 1 === line);
    if (d) toast(d.message, d.severity === "error" ? "error" : "info", 8000);
  });
  cm.on("changes", () => updateState());
  cm.on("cursorActivity", () => updateCommentBtn());
  cm.on("gutterClick", (_cm, line, gutter) => {
    if (gutter !== "comment-gutter" || !app.notes) return;
    const t = lineThreadsHere().find((x) => x.anchor.start - 1 <= line && line <= x.anchor.end - 1);
    if (t) app.notes.openDrawer("all");
  });

  const dirOf = (p) => (p && p.includes("/") ? p.slice(0, p.lastIndexOf("/") + 1) : "");
  /** Line comments are kept with the spec of the same folder; null when the file is elsewhere. */
  function commentSpec() {
    if (!active || !/\.(tla|cfg)$/.test(active) || active.startsWith("@induced/")) return null;
    if (app.spec && dirOf(app.spec) === dirOf(active)) return app.spec;
    return active.endsWith(".tla") ? active : null;
  }
  function selectedLines() {
    const a = cm.getCursor("from");
    const b = cm.getCursor("to");
    let end = b.line;
    if (b.ch === 0 && b.line > a.line) end--;
    return { start: a.line + 1, end: end + 1 };
  }
  function updateCommentBtn() {
    const ok = !!(app.notes && commentSpec());
    commentBtn.disabled = !ok;
    if (ok) {
      const { start, end } = selectedLines();
      commentBtn.textContent = `💬 Comment on line${end > start ? `s ${start}–${end}` : ` ${start}`}`;
    } else commentBtn.textContent = "💬 Comment on lines";
  }
  function lineThreadsHere() {
    if (!app.notes || !active || commentSpec() !== app.notes.spec) return [];
    const base = active.split("/").pop();
    return app.notes.lineThreads(base);
  }
  function renderCommentGutter() {
    cm.clearGutter("comment-gutter");
    for (const t of lineThreadsHere()) {
      const mk = h("span.comment-marker", { class: t.status, title: `${t.id} (${t.status}): ${t.messages[0] ? t.messages[0].text : ""}` }, "💬");
      if (t.anchor.start - 1 < cm.lineCount()) cm.setGutterMarker(t.anchor.start - 1, "comment-gutter", mk);
    }
  }
  if (app.notes) app.notes.onChange(renderCommentGutter);
  async function commentOnLines() {
    const spec = commentSpec();
    if (!spec || !app.notes) return;
    const b = buffers.get(active);
    if (isDirty(b) && !(await saveActive())) return;
    const { start, end } = selectedLines();
    const anchorEl = commentBtn;
    const { openPopover } = await import("./prose.js");
    openPopover(anchorEl, `Comment on ${active.split("/").pop()} line${end > start ? `s ${start}–${end}` : ` ${start}`}`, () => {
      const ta = h("textarea.n-text", { rows: 4, placeholder: "Write a comment for the agent…" });
      const quote = h("pre.n-quote", cm.getRange({ line: start - 1, ch: 0 }, { line: end - 1, ch: cm.getLine(end - 1).length }));
      const send = h("button.btn.sm.primary", { type: "button" }, "Post");
      const go = async () => {
        if (!ta.value.trim()) return ta.focus();
        send.disabled = true;
        try {
          await app.notes.addThread({ kind: "lines", file: active, start, end }, ta.value.trim(), spec);
          toast("Comment saved for the agent", "ok", 2000);
          document.querySelector(".popover .pop-head .btn:last-child")?.click();
          renderCommentGutter();
        } catch (e) { toast(`Could not post: ${e.message}`, "error"); send.disabled = false; }
      };
      send.addEventListener("click", go);
      ta.addEventListener("keydown", (ev) => { if ((ev.ctrlKey || ev.metaKey) && ev.key === "Enter") { ev.preventDefault(); go(); } });
      setTimeout(() => ta.focus(), 0);
      return h("div.n-composer", quote, ta, h("div.row", h("span.small.faint", "Saved next to the spec (.tlaviz/comments.json)"), h("span.grow"), send));
    });
  }

  const isDirty = (b) => b && !b.doc.isClean(b.cleanGen);

  function dirtyPaths() {
    const s = new Set();
    for (const b of buffers.values()) if (isDirty(b)) s.add(b.path);
    return s;
  }

  let lastDirtyKey = "";
  function updateState() {
    const b = buffers.get(active);
    const dirty = isDirty(b);
    stateLabel.textContent = b ? (dirty ? "● modified" : "saved") : "";
    stateLabel.style.color = dirty ? "var(--warn)" : "var(--fg-muted)";
    saveBtn.disabled = !b || !dirty;
    revertBtn.disabled = !b || !dirty;
    const text = b ? b.doc.getValue() : "";
    pcalBtn.hidden = !(b && b.path.endsWith(".tla") && /\(\*\s*--(fair\s+)?algorithm\b/.test(text));
    checkBtn.hidden = !app.spec;
    const dp = dirtyPaths();
    document.getElementById("editor-dirty-dot").hidden = dp.size === 0;
    const key = [...dp].sort().join("|");
    if (key !== lastDirtyKey) {
      lastDirtyKey = key;
      renderTabs();
      app.emit("dirty");
    }
  }

  function renderTabs() {
    clear(tabs);
    for (const b of buffers.values()) {
      const tab = h(
        "button.buffer-tab",
        { class: b.path === active ? "active" : "", role: "tab", "aria-selected": String(b.path === active), title: b.path, onclick: () => open(b.path) },
        basename(b.path),
        isDirty(b) ? h("span.dirty", "●") : null,
        h("span.close", { title: "Close", role: "button", "aria-label": `Close ${basename(b.path)}`, onclick: (ev) => { ev.stopPropagation(); closeBuffer(b.path); } }, "×"),
      );
      tabs.append(tab);
    }
  }

  function closeBuffer(path) {
    const b = buffers.get(path);
    if (!b) return;
    if (isDirty(b) && !confirm(`${path} has unsaved changes. Close anyway?`)) return;
    buffers.delete(path);
    if (active === path) {
      const next = [...buffers.keys()].pop();
      active = null;
      if (next) open(next);
      else { wrap.hidden = true; empty.hidden = false; }
    }
    updateState();
    renderTabs();
    app.emit("dirty");
  }

  async function load(path) {
    const data = await get(`/api/file?path=${encodeURIComponent(path)}`);
    const ext = path.split(".").pop();
    const doc = CodeMirror.Doc(data.content, MODES[ext] || null);
    const b = { path, doc, mtime: data.mtime, cleanGen: doc.changeGeneration(true), marks: [] };
    buffers.set(path, b);
    return b;
  }

  async function open(path, line, col) {
    if (!path) return;
    let b = buffers.get(path);
    try {
      if (!b) b = await load(path);
    } catch (e) {
      toast(`Cannot open ${path}: ${e.message}`, "error");
      return;
    }
    wrap.hidden = false;
    empty.hidden = true;
    if (active !== path) {
      active = path;
      cm.swapDoc(b.doc);
    }
    fileLabel.textContent = path;
    renderTabs();
    applyDiagnostics();
    updateState();
    updateCommentBtn();
    renderCommentGutter();
    cm.refresh();
    if (line) {
      const pos = { line: Math.max(0, line - 1), ch: Math.max(0, (col || 1) - 1) };
      cm.setCursor(pos);
      const top = cm.charCoords(pos, "local").top;
      cm.scrollTo(null, top - cm.getScrollInfo().clientHeight / 3);
      const handle = cm.addLineClass(pos.line, "background", "line-flash");
      setTimeout(() => cm.removeLineClass(handle, "background", "line-flash"), 1500);
    }
    cm.focus();
  }

  const saving = new Map(); // path -> in-flight save promise

  function save(path, opts) {
    if (saving.has(path)) return saving.get(path);
    const pr = doSave(path, opts).finally(() => saving.delete(path));
    saving.set(path, pr);
    return pr;
  }

  async function doSave(path, { reanalyze = true } = {}) {
    const b = buffers.get(path);
    if (!b) return false;
    const content = b.doc.getValue();
    const gen = b.doc.changeGeneration();
    try {
      let res;
      try {
        res = await put("/api/file", { path, content, expected_mtime: b.mtime });
      } catch (e) {
        if (e.status !== 409) throw e;
        if (!confirm(`${path} was changed on disk since it was opened.\nOverwrite it with your version?`)) return false;
        res = await put("/api/file", { path, content });
      }
      b.mtime = res.mtime;
      b.cleanGen = gen;
      updateState();
      setStatus(`Saved ${path}`);
      app.emit("saved", path);
      if (reanalyze && app.spec && /\.(tla|cfg)$/.test(path) && dirname(path) === dirname(app.spec)) app.analyze({ fresh: true });
      app.loadFiles();
      return true;
    } catch (e) {
      toast(`Save failed: ${e.message}`, "error");
      return false;
    }
  }

  async function saveActive() {
    if (!active) return true;
    if (!isDirty(buffers.get(active))) {
      setStatus("No changes to save");
      return true;
    }
    return save(active);
  }

  async function revert() {
    const b = buffers.get(active);
    if (!b || !confirm(`Discard unsaved changes to ${b.path}?`)) return;
    await reload(b, true);
  }

  async function reload(b, force = false) {
    try {
      const data = await get(`/api/file?path=${encodeURIComponent(b.path)}`);
      if (!force && data.mtime === b.mtime) return;
      if (data.content !== b.doc.getValue()) {
        const cursor = b.doc.getCursor();
        const scroll = b.path === active ? cm.getScrollInfo() : null;
        b.doc.setValue(data.content);
        b.doc.setCursor(cursor);
        if (scroll) cm.scrollTo(scroll.left, scroll.top);
      }
      b.mtime = data.mtime;
      b.cleanGen = b.doc.changeGeneration(true);
      updateState();
      applyDiagnostics();
    } catch (e) {
      toast(`Reload failed: ${e.message}`, "error");
    }
  }

  async function translate() {
    const b = buffers.get(active);
    if (!b) return;
    if (isDirty(b) && !(await save(b.path, { reanalyze: false }))) return;
    pcalBtn.disabled = true;
    pcalBtn.textContent = "⚙ Translating…";
    try {
      const res = await post("/api/pcal", { path: b.path });
      pcalOut.hidden = false;
      pcalOut.textContent = (res.ok ? "✅ PlusCal translation succeeded\n" : "❌ PlusCal translation failed\n") + (res.output || "");
      pcalMessages = (res.diagnostics || []).map((d) => ({ ...d, path: d.file ? app.moduleToPath(d.file) || b.path : b.path }));
      await reload(b, true);
      renderDiagnostics();
      if (res.ok) {
        toast("PlusCal translated", "ok", 2000);
        app.analyze({ fresh: true });
      } else {
        toast("PlusCal translation failed — see the output below the editor", "error");
      }
    } catch (e) {
      toast(`Translation failed: ${e.message}`, "error");
    } finally {
      pcalBtn.disabled = false;
      pcalBtn.textContent = "⚙ Translate PlusCal";
    }
  }

  // -- diagnostics ------------------------------------------------------------

  function applyDiagnostics() {
    cm.clearGutter("diag-gutter");
    for (const b of buffers.values()) {
      for (const m of b.marks) {
        if (m.clear) m.clear();
        else if (m.handle) b.doc.removeLineClass(m.handle, "background", m.cls);
      }
      b.marks = [];
    }
    const b = buffers.get(active);
    if (!b) return;
    const all = [...diagnostics, ...pcalMessages].filter((d) => d.path === active && d.line);
    const lastLine = b.doc.lineCount() - 1;
    for (const d of all) {
      const line = Math.min(lastLine, d.line - 1);
      const sev = d.severity === "error" ? "error" : d.severity === "warning" ? "warning" : "info";
      const marker = h("span.diag-marker", { class: sev, title: d.message }, sev === "error" ? "●" : sev === "warning" ? "▲" : "ℹ");
      cm.setGutterMarker(line, "diag-gutter", marker);
      const handle = b.doc.addLineClass(line, "background", `line-diag-${sev === "info" ? "warning" : sev}`);
      b.marks.push({ handle, cls: `line-diag-${sev === "info" ? "warning" : sev}` });
      if (d.col) {
        const text = b.doc.getLine(line) || "";
        const start = Math.min(text.length, d.col - 1);
        let end = start;
        while (end < text.length && /[\w'\\]/.test(text[end])) end++;
        if (end === start) end = Math.min(text.length, start + 1);
        if (end > start) b.marks.push(b.doc.markText({ line, ch: start }, { line, ch: end }, { className: `cm-diag-${sev === "info" ? "warning" : sev}`, title: d.message }));
      }
    }
  }

  function renderDiagnostics() {
    const all = [...diagnostics, ...pcalMessages];
    clear(diagList);
    diagPanel.hidden = all.length === 0;
    const errs = all.filter((d) => d.severity === "error").length;
    diagHead.textContent = `Problems (${errs} error${errs === 1 ? "" : "s"}, ${all.length - errs} other)`;
    for (const d of all) {
      const where = `${d.path ? basename(d.path) : d.file || "?"}${d.line ? ":" + d.line + (d.col ? ":" + d.col : "") : ""}`;
      diagList.append(
        h(
          "div.diag-item",
          {
            tabIndex: 0,
            role: "button",
            onclick: () => d.path && open(d.path, d.line, d.col),
            onkeydown: (ev) => { if (ev.key === "Enter") d.path && open(d.path, d.line, d.col); },
          },
          h("span.sev", { class: d.severity }, `${d.severity}`),
          h("span.where", where),
          h("span.msg", `${d.source && d.source !== "sany" ? "[" + d.source + "] " : ""}${d.message}`),
        ),
      );
    }
    applyDiagnostics();
  }

  app.on("analysis", () => {
    const a = app.analysis;
    if (!a || a.loading) return;
    diagnostics = (a.diagnostics || []).map((d) => ({ ...d, path: app.moduleToPath(d.file) || app.spec }));
    renderDiagnostics();
    updateState();
  });

  let shownSpec = null;
  async function openSpecFiles() {
    if (!app.spec) return;
    shownSpec = app.spec;
    await open(app.spec);
    if (app.cfg && !buffers.has(app.cfg)) {
      try {
        await load(app.cfg);
        renderTabs();
      } catch { /* ignore */ }
    }
  }

  app.on("spec", () => {
    pcalMessages = [];
    if (!panel.hidden && app.spec) openSpecFiles();
    updateState();
  });

  window.addEventListener("focus", () => {
    const b = buffers.get(active);
    if (b && !isDirty(b)) reload(b);
  });
  app.on("disk-change", () => {
    for (const b of buffers.values()) if (!isDirty(b)) reload(b);
  });

  return {
    open,
    async openAt(path, start, end) {
      await open(path, start, 1);
      if (end && end > start) cm.setSelection({ line: start - 1, ch: 0 }, { line: end - 1, ch: cm.getLine(end - 1).length });
    },
    saveActive,
    dirtyPaths,
    onShow() {
      if (app.spec && (!active || app.spec !== shownSpec)) openSpecFiles();
      else {
        cm.refresh();
        const b = buffers.get(active);
        if (b && !isDirty(b)) reload(b);
      }
    },
    get cm() { return cm; },
  };
}
