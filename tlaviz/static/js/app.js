// tlaviz web UI entry point: global state, sidebar, tabs, routing, status bar.
import { createNotes } from "./notes.js";
import { get, post, put, qs } from "./api.js";
import { h, $, $$, clear, toast, isTyping, Emitter, basename, dirname, stem, joinPath, fmtTime, setStatus } from "./util.js";
import { createOverview } from "./overview.js";
import { createEditor } from "./editor.js";
import { createCheck } from "./check.js";
import { createExplorer } from "./explorer.js";
import { createGraph } from "./graph.js";
import { createReview } from "./review.js";
import { getNotation, setNotation, setValueContext, setTypeProvider } from "./values.js";

const TABS = ["review", "explorer", "overview", "editor", "check", "graph"];

class App extends Emitter {
  constructor() {
    super();
    this.reviewView = "model";
    this.files = [];
    this.spec = null; // relative path of the selected .tla
    this.cfg = null; // relative path of the selected .cfg, or "" for none
    this.analysis = null; // {loading} | {error} | /api/analyze response
    this.health = null;
    this.tab = "review";
    this.sideMode = localStorage.getItem("tlaviz.sideMode") || "models";
    this.models = null;
    this.reviewStatic = null;
    this.analyzeSeq = 0;
    this.views = {};
  }

  // -- files -----------------------------------------------------------------

  async loadFiles() {
    try {
      const data = await get("/api/files");
      this.files = data.files;
      this.rootName = data.root;
      this.emit("files");
      if (this.views.review) await this.views.review.reloadModels();
    } catch (e) {
      toast(`Could not list files: ${e.message}`, "error");
    }
  }

  /** Setups (.cfg files) of a spec. Uses the server's assignment (each .cfg belongs to exactly one model)
   *  once /api/models has loaded; before that, falls back to the .cfg files in the same folder. */
  cfgsFor(specPath) {
    const assigned = this.models && this.models.models;
    if (assigned) return assigned.filter((m) => m.spec === specPath).map((m) => m.cfg).sort();
    const dir = dirname(specPath);
    return this.files.filter((f) => f.kind === "cfg" && dirname(f.path) === dir).map((f) => f.path).sort();
  }

  /** Whether `cfg` is a setup of a different model than `specPath` (known only once /api/models has loaded). */
  cfgBelongsElsewhere(specPath, cfg) {
    const assigned = this.models && this.models.models;
    if (!assigned || !cfg) return false;
    const owner = assigned.find((m) => m.cfg === cfg);
    return !!owner && owner.spec !== specPath;
  }

  defaultCfg(specPath) {
    const want = joinPath(dirname(specPath), stem(specPath) + ".cfg");
    if (this.files.some((f) => f.path === want)) return want;
    const own = this.models && this.models.models ? this.cfgsFor(specPath) : [];
    return own[0] || "";
  }

  /** Map a SANY module name (or path) to a workspace-relative file path. */
  moduleToPath(name) {
    if (!name) return this.spec;
    if (name.endsWith(".tla") || name.endsWith(".cfg")) {
      const hit = this.files.find((f) => f.path === name || name.endsWith("/" + f.path) || f.path.endsWith("/" + basename(name)) || f.path === basename(name));
      if (hit) return hit.path;
    }
    const mod = this.analysis && this.analysis.ir && this.analysis.ir.modules && this.analysis.ir.modules[name];
    if (mod && mod.path) {
      const hit = this.files.find((f) => mod.path === f.path || mod.path.endsWith("/" + f.path));
      if (hit) return hit.path;
    }
    const dir = this.spec ? dirname(this.spec) : "";
    const candidate = joinPath(dir, name + ".tla");
    if (this.files.some((f) => f.path === candidate)) return candidate;
    const any = this.files.find((f) => f.kind === "tla" && stem(f.path) === name);
    return any ? any.path : null;
  }

  // -- spec selection & analysis --------------------------------------------------

  selectSpec(path, cfg, { analyze = true, view } = {}) {
    if (!path) return;
    if (cfg === "@model") { cfg = undefined; view = "model"; }
    // Review page: the model review (everything) or one setup's page (its parameters and result).
    const newView = view || (cfg === undefined || cfg === null ? (path === this.spec ? this.reviewView : "model") : "setup");
    const viewChanged = newView !== this.reviewView;
    this.reviewView = newView;
    let newCfg = cfg === undefined || cfg === null ? (path === this.spec ? this.cfg : this.defaultCfg(path)) : cfg;
    // The API cannot express "no .cfg" when <Name>.cfg exists (omitted cfg means the default).
    if (!newCfg) newCfg = this.defaultCfg(path);
    // A setup of another model (e.g. from an old link) would check names this spec does not define.
    if (this.cfgBelongsElsewhere(path, newCfg)) newCfg = this.defaultCfg(path);
    const changed = path !== this.spec || newCfg !== this.cfg;
    this.spec = path;
    this.cfg = newCfg;
    this.updateHash();
    this.renderSpecPicker();
    this.renderTree();
    if (changed) {
      this.emit("spec");
      if (analyze) this.analyze();
    } else if (viewChanged) {
      this.updateHash();
      this.updateExportLink();
      this.renderTree();
      this.emit("view");
    }
  }

  /** The model review page (all setups together). */
  openModel(spec, section) {
    if (section) this.pendingSection = section;
    this.selectSpec(spec, spec === this.spec ? this.cfg : undefined, { view: "model" });
    this.setTab("review");
  }

  /** One setup's page (its parameters and its result). */
  openSetup(spec, cfg, section) {
    if (section) this.pendingSection = section;
    this.selectSpec(spec, cfg, { view: "setup" });
    this.setTab("review");
  }

  setCfg(cfg) {
    if (cfg === this.cfg) return;
    this.cfg = cfg;
    this.updateHash();
    this.renderSpecPicker();
    this.renderTree();
    this.emit("spec");
    this.analyze();
  }

  specParams() {
    return { path: this.spec, cfg: this.cfg || undefined };
  }

  /** fresh: wait for the analysis of the current files (after a save: show its diagnostics). */
  async analyze({ quiet = false, fresh = false } = {}) {
    if (!this.spec) return;
    const seq = ++this.analyzeSeq;
    const params = this.specParams();
    if (!quiet) {
      this.analysis = { loading: true, path: params.path, cfg: params.cfg };
      this.emit("analysis");
    }
    $("#status-analysis").textContent = "Analyzing…";
    try {
      const data = await post("/api/analyze", fresh ? { ...params, fresh: true } : params);
      if (seq !== this.analyzeSeq) return;
      // stale = the previous analysis; the server is already computing the new one
      if (data.stale) setTimeout(() => { if (seq === this.analyzeSeq) this.analyze({ quiet: true }); }, 2000);
      if (data.token) this.changeToken = data.token;
      this.analysis = data;
      const diags = (data.diagnostics || []).filter((d) => d.severity === "error").length;
      $("#status-analysis").textContent =
        `Analyzed ${fmtTime(data.analyzed_at)}${data.stale ? " (updating after an edit…)" : data.cached ? " (cached)" : ` in ${data.elapsed_ms} ms`}` + (diags ? ` · ${diags} error(s)` : "");
    } catch (e) {
      if (seq !== this.analyzeSeq) return;
      this.analysis = { error: e.message, status: e.status, path: params.path, cfg: params.cfg };
      $("#status-analysis").textContent = "Analysis failed";
    }
    this.emit("analysis");
  }

  get ir() {
    return this.analysis && this.analysis.ir ? this.analysis.ir : null;
  }

  get rootModule() {
    const ir = this.ir;
    return ir && ir.modules ? ir.modules[ir.root] : null;
  }

  /** All definitions across user modules: Map name -> {def, module}. Root module wins on clashes. */
  definitionIndex() {
    const map = new Map();
    const ir = this.ir;
    if (!ir || !ir.modules) return map;
    const mods = Object.values(ir.modules).sort((a, b) => (a.name === ir.root) - (b.name === ir.root));
    for (const m of mods) for (const d of m.definitions || []) map.set(d.name, { def: d, module: m.name });
    return map;
  }

  // -- navigation ------------------------------------------------------------------

  setTab(tab, { focus = false } = {}) {
    if (!TABS.includes(tab)) return;
    this.tab = tab;
    for (const t of TABS) {
      const btn = $(`#tabbtn-${t}`);
      btn.setAttribute("aria-selected", String(t === tab));
      btn.tabIndex = t === tab ? 0 : -1;
      $(`#tab-${t}`).hidden = t !== tab;
    }
    if (focus) $(`#tabbtn-${tab}`).focus();
    this.updateHash();
    this.updateExportLink();
    const view = this.views[tab];
    if (view && view.onShow) view.onShow();
  }

  openInEditor(path, line, col) {
    if (!path) return;
    this.setTab("editor");
    this.views.editor.open(path, line, col);
  }

  exploreFrom(values, note) {
    this.views.explorer.startFrom(values, note);
    this.setTab("explorer");
  }

  /** "⬇ Markdown": the reviewer's guide (model + setups), or the technical reference on the Docs tab. */
  updateExportLink() {
    const exp = $("#export-btn");
    if (!exp || !this.spec) return;
    const reference = this.tab === "overview";
    const cfg = reference ? this.cfg || undefined : this.reviewView === "model" ? "@model" : this.cfg || undefined;
    exp.href = `/api/export?${qs({ path: this.spec, cfg, kind: reference ? "reference" : undefined })}`;
    exp.setAttribute("download", stem(this.spec) + (reference ? ".md" : ".review.md"));
    exp.title = reference ? "Download the technical reference (Markdown)" : "Download the reviewer's guide: the model review and a short section per setup (Markdown)";
    exp.removeAttribute("aria-disabled");
  }

  updateHash() {
    const params = qs({ spec: this.spec, cfg: this.tab === "review" && this.reviewView === "model" ? "@model" : this.cfg === "" ? "-" : this.cfg });
    const hash = `#/${this.tab}${params ? "?" + params : ""}`;
    if (location.hash !== hash) history.replaceState(null, "", hash);
  }

  parseHash() {
    const m = /^#\/(\w+)(?:\?(.*))?$/.exec(location.hash);
    if (!m) return {};
    const p = new URLSearchParams(m[2] || "");
    const cfg = p.get("cfg");
    return { tab: m[1], spec: p.get("spec"), cfg: cfg === "-" ? "" : cfg };
  }

  // -- rendering: top bar & tree --------------------------------------------------

  renderSpecPicker() {
    const name = $("#spec-name");
    const sel = $("#cfg-select");
    clear(sel);
    if (!this.spec) {
      name.textContent = "No spec selected";
      sel.disabled = true;
      $("#reanalyze-btn").disabled = true;
      $("#export-btn").setAttribute("aria-disabled", "true");
      return;
    }
    name.textContent = this.spec.startsWith("@induced/") ? `${stem(this.spec).replace(/_Induced$/, "")} (simple spec, generated)` : this.spec;
    name.title = this.spec;
    sel.disabled = false;
    $("#reanalyze-btn").disabled = false;
    const cfgs = this.cfgsFor(this.spec);
    if (!this.defaultCfg(this.spec)) sel.append(h("option", { value: "" }, "(no .cfg)"));
    const opt = (c) => h("option", { value: c, selected: c === this.cfg }, basename(c));
    sel.append(...cfgs.map(opt));
    if (this.cfg && !cfgs.includes(this.cfg)) sel.append(h("option", { value: this.cfg }, basename(this.cfg)));
    sel.value = this.cfg || "";
    this.updateExportLink();
    $("#status-file").textContent = `${this.spec}${this.cfg ? " · " + basename(this.cfg) : ""}`;
  }

  setSideMode(mode) {
    this.sideMode = mode;
    try { localStorage.setItem("tlaviz.sideMode", mode); } catch { /* ignore */ }
    $("#side-models").setAttribute("aria-checked", String(mode === "models"));
    $("#side-files").setAttribute("aria-checked", String(mode === "files"));
    this.renderTree();
  }

  renderModels() {
    const tree = $("#file-tree");
    const filter = ($("#file-filter").value || "").toLowerCase();
    clear(tree);
    const data = this.models;
    if (!data) {
      tree.append(h("div.muted.small", { style: { padding: "8px" } }, "Loading models…"));
      return;
    }
    const groups = new Map();
    for (const m of data.models) {
      if (!m.spec) continue;
      const hay = `${m.spec} ${m.cfg} ${m.label} ${m.description}`.toLowerCase();
      if (filter && !hay.includes(filter)) continue;
      if (!groups.has(m.spec)) groups.set(m.spec, []);
      groups.get(m.spec).push(m);
    }
    for (const pr of data.proofs || []) {
      if (!groups.has(pr.spec) && (!filter || `${pr.spec} ${pr.proof}`.toLowerCase().includes(filter))) groups.set(pr.spec, []);
    }
    tree.append(h("div.side-title", { title: "A model is a .tla spec; each setup is one .cfg file (sizes + rules checked)" }, "Models and their setups"));
    if (!groups.size) tree.append(h("div.muted.small", { style: { padding: "4px 10px" } }, filter ? "No match." : "No setup (.cfg) files found. Switch to Files to open a spec."));
    for (const [spec, list] of [...groups.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
      list.sort((a, b) => (a.label === "Default setup" ? -1 : b.label === "Default setup" ? 1 : a.label.localeCompare(b.label)));
      const nProofs = (data.proofs || []).filter((x) => x.spec === spec).length;
      const headCount = [`${list.length} setup${list.length === 1 ? "" : "s"}`, nProofs ? `${nProofs} proof${nProofs === 1 ? "" : "s"}` : null].filter(Boolean).join(" · ");
      const box = h("div.model-group",
        h("button.model-spec", {
          title: `Model ${spec} — the full review of the model (all setups together)`,
          class: this.spec === spec && this.reviewView === "model" ? "active" : "",
          "aria-current": this.spec === spec && this.reviewView === "model" ? "true" : undefined,
          onclick: () => this.openModel(spec),
        }, h("span.model-spec-name", stem(spec)), h("span.model-spec-count", headCount), dirname(spec) ? h("span.faint.small", ` ${dirname(spec)}/`) : null));
      for (const m of list) {
        const active = this.spec === m.spec && this.cfg === m.cfg && this.reviewView === "setup";
        const st = m.setup || {};
        const badges = [];
        if (st.rules && st.rules[1]) badges.push(h("span.setup-badge", { title: "rules that must always hold, checked by this setup / stated by the model" }, `${st.rules[0]}/${st.rules[1]} rules`));
        if (st.properties) badges.push(h("span.setup-badge", { title: "checks 'eventually' properties" }, "liveness"));
        if (st.fairness) badges.push(h("span.setup-badge", { title: "the behavior includes fairness assumptions" }, "fairness"));
        if (st.deadlock_checked === false) badges.push(h("span.setup-badge.warn", { title: "this setup does not report states where nothing can happen" }, "no stuck-state check"));
        if (st.author_says_expected_to_fail) badges.push(h("span.setup-badge.author", { title: "the author's note says so (not verified)" }, "expected to fail (author)"));
        box.append(
          h(
            "button.model-item",
            { class: active ? "active" : "", "aria-current": active ? "true" : undefined, title: `Setup ${m.label} (${m.cfg})${st.note ? "\nAuthor's note: " + st.note : ""}`, onclick: () => this.openSetup(m.spec, m.cfg) },
            h("span.model-label", h("span.setup-word", "Setup: "), m.label, (() => { const sm = this.modelSummaries && this.modelSummaries.get(`${m.spec}|${m.cfg}`); return sm && sm.ran ? h("span.model-sum", { class: sm.bad ? "bad" : "" }, sm.text) : null; })()),
            st.sizes ? h("span.setup-sizes", st.sizes) : null,
            (() => { const rc = this.reviewCounts && this.reviewCounts.get(`${m.spec}|${m.cfg}`); return rc ? h("span.setup-reviewed", { title: "rules of this setup you have checked off as reviewed" }, `✓ ${rc}`) : null; })(),
            badges.length ? h("span.setup-badges", badges) : null,
            st.note || m.description ? h("span.model-desc", h("span.author-tag", "author's note: "), st.note || m.description) : null,
          ),
        );
      }
      // The simple spec(s) this model claims to behave like: once per model (not per setup).
      const seenRefine = new Set();
      for (const m of list) {
        for (const link of (this.refineLinks && this.refineLinks.get(`${m.spec}|${m.cfg}`)) || []) {
          if (seenRefine.has(link.label)) continue;
          seenRefine.add(link.label);
          const on = this.spec === link.info.path;
          box.append(h("button.model-item.proof-item.refine-link", {
            class: on ? "active" : "",
            title: `${link.info.label}\nGenerated read-only model (not in your folder)`,
            onclick: () => { this.inducedInfo = link.info; this.selectSpec(link.info.path, link.info.cfg, { view: "model" }); this.setTab("review"); },
          }, h("span.model-label", `↳ ${link.label}`), h("span.model-desc", "The simpler spec this model claims to behave like")));
        }
      }
      for (const pr of (data.proofs || []).filter((x) => x.spec === spec)) {
        box.append(h("button.model-item.proof-item", {
          title: `${pr.proof}\nTLAPS proof about ${stem(spec)}`,
          onclick: () => { this.openModel(spec, "proofs"); if (this.views.review.scrollTo) this.views.review.scrollTo("proofs"); },
        }, h("span.model-label", "Proof — covers every size"), h("span.model-desc", `${pr.label.replace(/^Proof: /, "")} (TLAPS)`)));
      }
      tree.append(box);
    }
    const loose = (data.specs_without_model || []).filter((p) => !filter || p.toLowerCase().includes(filter));
    if (loose.length) {
      const det = h("details.model-loose", h("summary", `Modules without a model (${loose.length})`));
      for (const p of loose) det.append(h("button.model-item", { class: this.spec === p ? "active" : "", title: p, onclick: () => this.selectSpec(p) }, h("span.model-label", stem(p)), h("span.model-desc", "Used by other specs; cannot be checked on its own")));
      tree.append(det);
    }
  }

  renderTree() {
    if (this.sideMode === "models") {
      this.renderModels();
      return;
    }
    const tree = $("#file-tree");
    const filter = ($("#file-filter").value || "").toLowerCase();
    const dirty = this.views.editor ? this.views.editor.dirtyPaths() : new Set();
    const files = this.files.filter((f) => !filter || f.path.toLowerCase().includes(filter));
    clear(tree);
    if (!this.files.length) {
      tree.append(h("div.empty.small", "No .tla / .cfg files in this folder."));
      return;
    }
    if (!files.length) {
      tree.append(h("div.muted.small", { style: { padding: "8px" } }, "No match."));
      return;
    }
    const byDir = new Map();
    for (const f of files) {
      const d = dirname(f.path);
      if (!byDir.has(d)) byDir.set(d, []);
      byDir.get(d).push(f);
    }
    const fileBtn = (f, extraClass = "") => {
      const cls = [extraClass, f.path === this.spec ? "active" : "", f.path === this.cfg ? "active-cfg" : "", dirty.has(f.path) ? "dirty" : ""].join(" ");
      return h(
        "button.tree-file",
        {
          class: cls,
          title: f.path + (f.kind === "tla" ? " — select spec" : f.kind === "cfg" ? " — use as model (double-click: edit)" : " — open in editor"),
          "aria-current": f.path === this.spec ? "true" : undefined,
          onclick: () => this.onFileClick(f),
          ondblclick: () => this.openInEditor(f.path),
        },
        h("span.ficon", { class: f.kind }, f.kind.toUpperCase()),
        h("span.fname", basename(f.path)),
      );
    };
    for (const [dir, list] of [...byDir.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
      const container = dir ? h("div.tree-children") : tree;
      const tlas = list.filter((f) => f.kind === "tla");
      const owner = new Map();
      for (const f of list.filter((x) => x.kind === "cfg")) {
        let best = null;
        for (const t of tlas) if (stem(f.path).startsWith(stem(t.path)) && (!best || stem(t.path).length > stem(best.path).length)) best = t;
        owner.set(f.path, best ? best.path : null);
      }
      for (const t of tlas) {
        container.append(fileBtn(t));
        for (const f of list) if (f.kind === "cfg" && owner.get(f.path) === t.path) container.append(fileBtn(f, "is-cfg"));
      }
      for (const f of list) if (f.kind !== "tla" && !(f.kind === "cfg" && owner.get(f.path))) container.append(fileBtn(f));
      if (dir) {
        const det = h("details.tree-dir", { open: true }, h("summary", { title: dir }, dir + "/"), container);
        tree.append(det);
      }
    }
  }

  onFileClick(f) {
    if (f.kind === "tla") {
      this.selectSpec(f.path, f.path === this.spec ? this.cfg : undefined);
      if (this.tab === "editor") this.views.editor.open(f.path);
      return;
    }
    if (f.kind === "cfg") {
      const dir = dirname(f.path);
      const tlas = this.files.filter((x) => x.kind === "tla" && dirname(x.path) === dir);
      let owner = null;
      for (const t of tlas) if (stem(f.path).startsWith(stem(t.path)) && (!owner || stem(t.path).length > stem(owner.path).length)) owner = t;
      if (this.spec && dirname(this.spec) === dir && (!owner || owner.path === this.spec)) {
        this.setCfg(f.path);
      } else if (owner) {
        this.selectSpec(owner.path, f.path);
      } else {
        this.openInEditor(f.path);
        return;
      }
      if (this.tab === "editor") this.views.editor.open(f.path);
      return;
    }
    this.openInEditor(f.path);
  }

  async newFile() {
    const dir = this.spec ? dirname(this.spec) : "";
    const name = prompt("New file name (.tla or .cfg), relative to the workspace root:", joinPath(dir, "NewSpec.tla"));
    if (!name) return;
    if (!/\.(tla|cfg)$/.test(name)) {
      toast("File name must end with .tla or .cfg", "error");
      return;
    }
    if (this.files.some((f) => f.path === name)) {
      toast(`${name} already exists`, "error");
      return;
    }
    const mod = stem(name);
    const content = name.endsWith(".tla")
      ? `---- MODULE ${mod} ----\nEXTENDS Naturals\n\nVARIABLE x\n\nInit == x = 0\n\nNext == x' = x + 1\n\nSpec == Init /\\ [][Next]_x\n====\n`
      : `INIT Init\nNEXT Next\n`;
    try {
      await put("/api/file", { path: name, content });
      await this.loadFiles();
      if (name.endsWith(".tla")) this.selectSpec(name);
      this.openInEditor(name);
    } catch (e) {
      toast(`Could not create ${name}: ${e.message}`, "error");
    }
  }

  // -- health ----------------------------------------------------------------------

  async loadHealth() {
    const el = $("#status-tools");
    try {
      const hlt = await get("/api/health");
      this.health = hlt;
      const parts = [];
      el.className = "status-item " + (hlt.ok ? "status-ok" : "status-bad");
      parts.push(hlt.java && hlt.java.ok ? `Java ${(hlt.java.version || "").replace(/^\w+ version /, "").replace(/"/g, "")}` : "Java missing");
      parts.push(hlt.tla2tools && hlt.tla2tools.ok ? (hlt.tla2tools.version || "tla2tools.jar").replace(/ of .*/, "") : "tla2tools.jar missing");
      const missing = Object.entries(hlt.modules || {}).filter(([, ok]) => !ok).map(([m]) => m);
      if (missing.length) {
        parts.push(`missing modules: ${missing.join(", ")}`);
        if (hlt.ok) el.className = "status-item status-warn";
      }
      el.textContent = parts.join(" · ");
      el.title = [
        `tlaviz ${hlt.tlaviz}`,
        `root: ${hlt.root}`,
        `java: ${hlt.java.path || hlt.java.error || "?"}`,
        `tla2tools: ${hlt.tla2tools.path || hlt.tla2tools.error || "?"}`,
      ].join("\n");
      this.emit("health");
    } catch (e) {
      el.className = "status-item status-bad";
      el.textContent = "Server unreachable";
    }
  }
}

// ---------------------------------------------------------------------------

const app = new App();
window.tlaviz = app; // handy for debugging from the console

function setupTheme() {
  const order = ["auto", "light", "dark"];
  const icons = { auto: "◐", light: "☀", dark: "☾" };
  const btn = $("#theme-btn");
  const sync = () => {
    const t = document.documentElement.getAttribute("data-theme") || "light";
    btn.textContent = icons[t];
    btn.title = `Theme: ${t} (click to change)`;
  };
  btn.addEventListener("click", () => {
    const cur = document.documentElement.getAttribute("data-theme") || "auto";
    const next = order[(order.indexOf(cur) + 1) % order.length];
    document.documentElement.setAttribute("data-theme", next);
    try { localStorage.setItem("tlaviz.theme", next); } catch { /* ignore */ }
    sync();
    app.emit("theme");
  });
  window.matchMedia("(prefers-color-scheme: dark)").addEventListener("change", () => {
    if ((document.documentElement.getAttribute("data-theme") || "auto") === "auto") app.emit("theme");
  });
  sync();
}

function setupTabs() {
  for (const t of TABS) $(`#tabbtn-${t}`).addEventListener("click", () => app.setTab(t));
  $(".tabs").addEventListener("keydown", (ev) => {
    const i = TABS.indexOf(app.tab);
    if (ev.key === "ArrowRight") app.setTab(TABS[(i + 1) % TABS.length], { focus: true });
    else if (ev.key === "ArrowLeft") app.setTab(TABS[(i + TABS.length - 1) % TABS.length], { focus: true });
    else if (ev.key === "Home") app.setTab(TABS[0], { focus: true });
    else if (ev.key === "End") app.setTab(TABS[TABS.length - 1], { focus: true });
    else return;
    ev.preventDefault();
  });
}

function setupKeys() {
  document.addEventListener("keydown", (ev) => {
    if (ev.altKey && !ev.ctrlKey && !ev.metaKey && /^Digit[1-6]$/.test(ev.code)) {
      ev.preventDefault();
      app.setTab(TABS[Number(ev.code.slice(5)) - 1]);
      return;
    }
    if ((ev.ctrlKey || ev.metaKey) && !ev.altKey && ev.key.toLowerCase() === "s") {
      ev.preventDefault();
      app.views.editor.saveActive();
      return;
    }
    if (document.querySelector(".viewer") || $("#help-dialog").open) return;
    if (!isTyping(ev) && !ev.ctrlKey && !ev.metaKey && !ev.altKey) {
      if (ev.key === "/") {
        ev.preventDefault();
        if (document.body.classList.contains("sidebar-collapsed")) toggleSidebar();
        $("#file-filter").focus();
        return;
      }
      if (ev.key === "?") {
        $("#help-dialog").showModal();
        return;
      }
    }
    const view = app.views[app.tab];
    if (view && view.onKey) view.onKey(ev);
  });
}

function toggleSidebar() {
  const collapsed = document.body.classList.toggle("sidebar-collapsed");
  $("#sidebar-toggle").setAttribute("aria-expanded", String(!collapsed));
}

/**
 * Notice edits on disk (by the agent or another editor): poll the spec folder's fingerprint and
 * reload quietly when the page is idle, or offer a "Refresh" banner while you are busy.
 */
function setupChangeWatcher() {
  const banner = h("div.disk-banner", { role: "status", hidden: true },
    h("span", "The spec changed on disk."), h("button.btn.sm.primary", { type: "button", onclick: () => refreshNow() }, "Refresh"),
    h("button.icon-btn.small", { type: "button", "aria-label": "Dismiss", onclick: () => { banner.hidden = true; } }, "✕"));
  document.body.append(banner);
  let pending = false;
  const busy = () => {
    const a = document.activeElement;
    const typing = a && (a.tagName === "TEXTAREA" || (a.tagName === "INPUT" && /^(text|search|number)$/.test(a.type)) || a.isContentEditable);
    const editor = app.views.editor;
    const dirty = editor && editor.dirtyPaths && editor.dirtyPaths().size > 0;
    const review = app.views.review;
    return typing || dirty || (review && review.busy);
  };
  function refreshNow() {
    pending = false;
    banner.hidden = true;
    app.analyze({ quiet: true });
    app.emit("disk-change");
  }
  setInterval(async () => {
    if (document.visibilityState !== "visible" || !app.spec || app.spec.startsWith("@induced/") || !app.changeToken) return;
    try {
      const d = await get(`/api/changes?path=${encodeURIComponent(app.spec)}&since=${encodeURIComponent(app.changeToken)}`);
      if (d.changed) { app.changeToken = d.token; pending = true; }
    } catch { /* server busy or gone: try again later */ }
    if (pending) {
      if (busy()) banner.hidden = false;
      else refreshNow();
    }
  }, 3000);
}

async function main() {
  if (!window.CodeMirror || !window.marked || !window.DOMPurify) {
    throw new Error("vendored libraries (CodeMirror / marked / DOMPurify) failed to load");
  }
  await import("./tla-mode.js");
  setupTheme();
  setupTabs();
  setupKeys();
  $("#sidebar-toggle").addEventListener("click", toggleSidebar);
  if (window.innerWidth < 760) toggleSidebar();
  $("#help-btn").addEventListener("click", () => $("#help-dialog").showModal());
  $("#reanalyze-btn").addEventListener("click", () => app.analyze({ fresh: true }));
  $("#cfg-select").addEventListener("change", (ev) => app.setCfg(ev.target.value));
  $("#file-filter").addEventListener("input", () => app.renderTree());
  $("#file-filter").addEventListener("keydown", (ev) => {
    if (ev.key === "Escape") { ev.target.value = ""; app.renderTree(); ev.target.blur(); }
    if (ev.key === "Enter") { const first = $("#file-tree .tree-file"); if (first) first.click(); }
  });
  $("#refresh-files-btn").addEventListener("click", async () => { await app.loadFiles(); toast("File list refreshed", "ok", 1200); });
  $("#new-file-btn").addEventListener("click", () => app.newFile());
  $("#side-models").addEventListener("click", () => app.setSideMode("models"));
  $("#side-files").addEventListener("click", () => app.setSideMode("files"));
  app.setSideMode(app.sideMode);
  app.on("models", (m) => {
    app.models = m;
    // Now that we know which model each setup belongs to, drop a setup that belongs to another model
    // (e.g. from an old link) and refresh the setup picker.
    if (app.spec && app.cfgBelongsElsewhere(app.spec, app.cfg)) app.setCfg(app.defaultCfg(app.spec));
    app.renderSpecPicker();
    app.renderTree();
  });

  // Friendly values: model value -> constant set, and declared variable types.
  const syncValueContext = () => {
    const rs = app.reviewStatic;
    const a = app.analysis;
    setValueContext((rs && rs.model_value_sets) || (a && a.model_value_sets) || null);
    setTypeProvider((name) => {
      const v = app.reviewStatic && app.reviewStatic.variables ? app.reviewStatic.variables[name] : null;
      if (!v) return null;
      const tla = v.type_prose && v.type_prose.tla ? v.type_prose.tla : null;
      return v.type_tag || tla ? { tag: v.type_tag || null, tla } : null;
    });
  };
  app.on("analysis", syncValueContext);
  app.on("review-static", syncValueContext);
  const notationBtn = $("#notation-btn");
  const syncNotationBtn = () => {
    const tla = getNotation() === "tla";
    notationBtn.setAttribute("aria-pressed", String(tla));
    notationBtn.classList.toggle("on", tla);
    notationBtn.title = tla ? "Showing values in TLA+ notation (click for plain values)" : "Show values in TLA+ notation (for experts)";
  };
  notationBtn.addEventListener("click", () => {
    setNotation(getNotation() === "tla" ? "friendly" : "tla");
    syncNotationBtn();
    app.emit("notation");
  });
  syncNotationBtn();
  app.notes = createNotes(app);
  app.notes.mountTopbar();
  app.on("spec", () => { if (app.spec) app.notes.load(app.spec, app.cfg); });
  app.views.review = createReview(app, $("#tab-review"));
  app.views.overview = createOverview(app, $("#tab-overview"));
  app.views.editor = createEditor(app, $("#tab-editor"));
  app.views.check = createCheck(app, $("#tab-check"));
  app.views.explorer = createExplorer(app, $("#tab-explorer"));
  app.views.graph = createGraph(app, $("#tab-graph"));
  app.on("files", () => { app.renderTree(); app.renderSpecPicker(); });
  app.on("dirty", () => app.renderTree());

  window.addEventListener("beforeunload", (ev) => {
    if (app.views.editor.dirtyPaths().size) {
      ev.preventDefault();
      ev.returnValue = "";
    }
  });

  window.addEventListener("hashchange", () => {
    const r = app.parseHash();
    const spec = r.spec && app.files.some((f) => f.path === r.spec) ? r.spec : app.spec;
    const cfg = r.cfg === null || r.cfg === undefined ? undefined : r.cfg;
    if (spec && (spec !== app.spec || (cfg !== undefined && cfg !== app.cfg))) app.selectSpec(spec, cfg);
    if (r.tab && TABS.includes(r.tab) && r.tab !== app.tab) app.setTab(r.tab);
  });

  setupChangeWatcher();
  app.loadHealth();
  await app.loadFiles();
  const route = app.parseHash();
  let spec = route.spec && app.files.some((f) => f.path === route.spec) ? route.spec : null;
  let routeCfg = route.cfg;
  if (!spec) {
    const firstModel = app.models && app.models.models && app.models.models.find((m) => m.spec);
    if (firstModel) { spec = firstModel.spec; routeCfg = undefined; }
  }
  if (!spec) {
    const tlas = app.files.filter((f) => f.kind === "tla");
    const withCfg = tlas.find((f) => app.defaultCfg(f.path));
    spec = (withCfg || tlas[0] || {}).path || null;
  }
  app.setTab(TABS.includes(route.tab) ? route.tab : "review");
  if (spec) {
    const cfg = routeCfg !== route.cfg ? routeCfg : route.spec === spec && route.cfg !== null && route.cfg !== undefined && (route.cfg === "" || app.files.some((f) => f.path === route.cfg)) ? route.cfg : undefined;
    app.selectSpec(spec, cfg);
  } else {
    app.emit("spec");
  }
  setStatus("");
}

main().catch((e) => {
  console.error(e);
  toast(`tlaviz failed to start: ${e.message}`, "error", 20000);
});
