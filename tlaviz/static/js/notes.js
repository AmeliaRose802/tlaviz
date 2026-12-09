// Review marks ("I reviewed this", stale when the definition or a helper changes) and
// comment threads shared with the agent editing the spec (<spec dir>/.tlaviz/comments.json).
import { get, post, put } from "./api.js";
import { h, clear, toast } from "./util.js";
import { openPopover, highlightTla } from "./prose.js";

const KIND_WORD = { rule: "Rule", step: "Step", variable: "Variable", setup: "Setup", proof: "Proof", lines: "Lines", spec: "Whole spec" };
const STATUS = {
  open: { label: "Open — waiting for the agent", cls: "c-open" },
  answered: { label: "Answered — agent replied", cls: "c-answered" },
  resolved: { label: "Resolved", cls: "c-resolved" },
};
const HIDE_KEY = "tlaviz.hideReviewed";

/** Line diff (LCS) of two texts → [{op: " "|"-"|"+", line}]. */
export function lineDiff(a, b) {
  const x = String(a || "").split("\n");
  const y = String(b || "").split("\n");
  const n = x.length;
  const m = y.length;
  const L = Array.from({ length: n + 1 }, () => new Int32Array(m + 1));
  for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--) L[i][j] = x[i] === y[j] ? L[i + 1][j + 1] + 1 : Math.max(L[i + 1][j], L[i][j + 1]);
  const out = [];
  let i = 0;
  let j = 0;
  while (i < n && j < m) {
    if (x[i] === y[j]) { out.push({ op: " ", line: x[i] }); i++; j++; }
    else if (L[i + 1][j] >= L[i][j + 1]) out.push({ op: "-", line: x[i++] });
    else out.push({ op: "+", line: y[j++] });
  }
  while (i < n) out.push({ op: "-", line: x[i++] });
  while (j < m) out.push({ op: "+", line: y[j++] });
  return out;
}

function diffBlock(changed) {
  return h("div.n-diffs", (changed || []).map((c) => {
    const rows = c.before == null ? [{ op: "+", line: c.after }] : c.after == null ? [{ op: "-", line: c.before }] : lineDiff(c.before, c.after);
    const lines = rows.flatMap((r) => String(r.line).split("\n").map((l) => ({ op: r.op, line: l })));
    return h("div.n-diff",
      h("div.n-diff-head", h("code", c.name), c.before == null ? " — new" : c.after == null ? " — removed" : " — changed"),
      h("pre.n-diff-body", lines.map((r) => h("div", { class: r.op === "+" ? "add" : r.op === "-" ? "del" : "same" }, h("span.n-op", r.op === " " ? " " : r.op), r.line || " "))));
  }));
}

function when(ts) {
  if (!ts) return "";
  const d = new Date(ts * 1000);
  const s = (Date.now() - d.getTime()) / 1000;
  if (s < 60) return "just now";
  if (s < 3600) return `${Math.round(s / 60)} min ago`;
  if (s < 86400) return `${Math.round(s / 3600)} h ago`;
  return d.toLocaleString();
}

const anchorKey = (a) => (a.kind === "lines" ? `lines:${a.file}:${a.start}-${a.end}` : a.kind === "spec" ? "spec" : `${a.kind}:${a.name}`);
export function anchorLabel(a) {
  if (a.kind === "lines") return `${a.file} lines ${a.start}${a.end !== a.start ? `–${a.end}` : ""}`;
  if (a.kind === "spec") return "the whole spec";
  return `${KIND_WORD[a.kind] || a.kind} ${a.kind === "setup" ? String(a.name).split("/").pop() : a.name}`;
}

export function createNotes(app) {
  const st = {
    spec: null, cfg: null, marks: {}, threads: [], counts: { open: 0, answered: 0, resolved: 0 },
    hide: localStorage.getItem(HIDE_KEY) !== "0", composing: new Set(), noting: new Set(), replyAt: new Map(), loaded: false,
  };
  const cardRefreshers = new Set();
  const groupRefreshers = new Set();
  const otherRefreshers = new Set();
  let lastThreadsJson = "";
  let marksTick = 0;

  function refreshAll() {
    for (const set of [cardRefreshers, groupRefreshers, otherRefreshers]) {
      for (const fn of [...set]) if (fn() === false) set.delete(fn);
    }
  }

  // Proof cards live in their own module (the proof .tla): its marks/threads are kept per path.
  const extra = new Map(); // path -> marks
  const usable = (p) => p && !p.startsWith("@induced/");
  const q = (p) => `path=${encodeURIComponent(p)}${p === st.spec && st.cfg ? `&cfg=${encodeURIComponent(st.cfg)}` : ""}`;

  async function loadMarks() {
    if (!usable(st.spec)) { st.marks = {}; return; }
    try {
      const d = await get(`/api/marks?${q(st.spec)}`);
      st.marks = d.marks || {};
      if (d.analysis_stale) soon();
    } catch { st.marks = {}; }
    for (const p of extra.keys()) {
      try { extra.set(p, (await get(`/api/marks?${q(p)}`)).marks || {}); } catch { extra.set(p, {}); }
    }
  }

  async function loadThreads() {
    if (!usable(st.spec)) { st.threads = []; return false; }
    try {
      const all = [];
      for (const p of [st.spec, ...extra.keys()]) {
        const d = await get(`/api/comments?${q(p)}`);
        if (d.analysis_stale) soon();
        for (const t of d.threads || []) all.push({ ...t, _path: p });
      }
      const js = JSON.stringify(all);
      if (js === lastThreadsJson) return false;
      lastThreadsJson = js;
      st.threads = all;
      return true;
    } catch { return false; }
  }

  // A read answered from the previous analysis (the spec just changed): look again shortly.
  let soonTimer = null;
  function soon() {
    if (soonTimer) return;
    soonTimer = setTimeout(async () => {
      soonTimer = null;
      lastThreadsJson = "";
      await Promise.all([loadMarks(), loadThreads()]);
      refreshAll();
      updateSidebarCounts();
    }, 1500);
  }

  app.on("disk-change", () => soon());

  async function load(spec, cfg) {
    const same = spec === st.spec && cfg === st.cfg;
    st.spec = spec; st.cfg = cfg;
    if (!same) { st.marks = {}; st.threads = []; lastThreadsJson = ""; st.loaded = false; extra.clear(); }
    await Promise.all([loadMarks(), loadThreads()]);
    st.loaded = true;
    refreshAll();
    updateSidebarCounts();
  }

  /** Track another module (a proof) next to the spec. */
  async function watchPath(path) {
    if (!usable(path) || path === st.spec || extra.has(path)) return;
    extra.set(path, {});
    lastThreadsJson = "";
    await Promise.all([loadMarks(), loadThreads()]);
    refreshAll();
  }

  setInterval(async () => {
    if (document.visibilityState !== "visible" || !st.spec) return;
    let changed = await loadThreads();
    if (++marksTick % 3 === 0) {
      const before = JSON.stringify([st.marks, [...extra.values()]]);
      await loadMarks();
      changed = changed || before !== JSON.stringify([st.marks, [...extra.values()]]);
    }
    if (changed) { refreshAll(); updateSidebarCounts(); }
  }, 5000);

  // -- marks ---------------------------------------------------------------------------

  const marksAt = (path) => (!path || path === st.spec ? st.marks : extra.get(path) || {});
  const markOf = (kind, name, path) => marksAt(path)[`${kind}:${name}`] || null;
  const isReviewed = (kind, name, path) => { const m = markOf(kind, name, path); return !!m && m.state === "reviewed"; };

  async function setMark(kind, name, reviewed, note, path = st.spec) {
    try {
      const d = await put("/api/marks", { path, cfg: path === st.spec ? st.cfg : undefined, kind, name, reviewed, note });
      if (path === st.spec) st.marks = d.marks || {}; else extra.set(path, d.marks || {});
      refreshAll();
      updateSidebarCounts();
    } catch (e) { toast(`Could not save: ${e.message}`, "error"); }
  }

  // -- comments -------------------------------------------------------------------------

  async function addThread(anchor, text, path = st.spec) {
    const d = await post("/api/comments", { path, cfg: path === st.spec ? st.cfg : undefined, anchor, text, setup: st.cfg });
    lastThreadsJson = "";
    await loadThreads();
    refreshAll();
    return d.thread;
  }
  async function replyThread(t, text) {
    await post(`/api/comments/${encodeURIComponent(t.id)}/reply`, { path: t._path || st.spec, text });
    lastThreadsJson = ""; await loadThreads(); refreshAll();
  }
  async function setStatus(t, status) {
    await post(`/api/comments/${encodeURIComponent(t.id)}/status`, { path: t._path || st.spec, status });
    lastThreadsJson = ""; await loadThreads(); refreshAll();
  }

  const drafts = new Map(); // composer key -> text, so live refreshes never lose what you typed
  let focusedDraft = null;
  function composer(onSend, onCancel, placeholder = "Write a comment for the agent…", draftKey = placeholder) {
    const ta = h("textarea.n-text", { rows: 3, placeholder, "aria-label": placeholder });
    ta.value = drafts.get(draftKey) || "";
    ta.addEventListener("input", () => drafts.set(draftKey, ta.value));
    ta.addEventListener("focus", () => { focusedDraft = draftKey; });
    ta.addEventListener("blur", () => { setTimeout(() => { if (focusedDraft === draftKey && document.activeElement !== ta) focusedDraft = null; }, 0); });
    const cancel = () => { drafts.delete(draftKey); onCancel(); };
    const send = h("button.btn.sm.primary", { type: "button" }, "Post");
    const go = async () => {
      const text = ta.value.trim();
      if (!text) { ta.focus(); return; }
      send.disabled = true;
      try { drafts.delete(draftKey); await onSend(text); } catch (e) { drafts.set(draftKey, text); toast(`Could not post: ${e.message}`, "error"); send.disabled = false; }
    };
    send.addEventListener("click", go);
    ta.addEventListener("keydown", (ev) => { if ((ev.ctrlKey || ev.metaKey) && ev.key === "Enter") { ev.preventDefault(); go(); } if (ev.key === "Escape") { ev.stopPropagation(); cancel(); } });
    const box = h("div.n-composer", ta, h("div.row", h("span.small.faint", "Ctrl+Enter to post · saved in the spec's folder (.tlaviz/comments.json) so the agent can read it"), h("span.grow"),
      h("button.btn.sm.ghost", { type: "button", onclick: cancel }, "Cancel"), send));
    if (!drafts.has(draftKey) || focusedDraft === draftKey) {
      setTimeout(() => { ta.focus(); ta.setSelectionRange(ta.value.length, ta.value.length); }, 0);
    }
    drafts.set(draftKey, ta.value);
    return box;
  }

  function threadEl(t, { showAnchor = false, loc = showAnchor ? "drawer" : "card" } = {}) {
    const S = STATUS[t.status] || STATUS.open;
    const el = h("div.n-thread", { class: S.cls, "data-thread": t.id });
    el.append(h("div.n-thread-head",
      h("span.n-status", { class: S.cls }, S.label),
      showAnchor ? h("button.linklike.small", { onclick: () => jumpTo(t.anchor) }, `on ${anchorLabel(t.anchor)}`) : null,
      t.setup ? h("span.small.faint", `setup ${t.setup.replace(/\.cfg$/, "")}`) : null,
      h("span.grow"), h("span.small.faint", t.id)));
    if (t.anchor_state === "changed") {
      el.append(h("details.n-changed", h("summary", "⚠ The spec changed since this comment — check the reply against what actually changed"), diffBlock(t.changed)));
    } else if (t.anchor_state === "gone") {
      el.append(h("div.n-changed.gone", "What this comment was about no longer exists in the spec."));
    }
    for (const m of t.messages || []) {
      const you = m.author === "reviewer";
      el.append(h("div.n-msg", { class: you ? "you" : "agent" },
        h("div.n-msg-head", h("span.n-author", { class: you ? "you" : "agent", title: m.author }, you ? "You" : `Agent${m.author && m.author !== "agent" ? ` (${m.author})` : ""}`), h("span.small.faint", when(m.at))),
        h("div.n-msg-text", m.text)));
    }
    const tkey = `${t._path || ""}|${t.id}`;
    const actions = h("div.row.n-actions");
    if (st.replyAt.get(tkey) === loc) {
      el.append(composer(async (text) => { st.replyAt.delete(tkey); await replyThread(t, text); }, () => { st.replyAt.delete(tkey); refreshAll(); }, "Reply…", `reply:${tkey}`));
    } else {
      actions.append(h("button.btn.sm", { type: "button", onclick: () => { st.replyAt.set(tkey, loc); refreshAll(); } }, st.replyAt.has(tkey) ? "Reply here" : "Reply"));
    }
    actions.append(t.status === "resolved"
      ? h("button.btn.sm.ghost", { type: "button", onclick: () => setStatus(t, "open").catch((e) => toast(e.message, "error")) }, "Reopen")
      : h("button.btn.sm.ghost", { type: "button", onclick: () => setStatus(t, "resolved").catch((e) => toast(e.message, "error")) }, "✓ Resolve"));
    el.append(actions);
    return el;
  }

  // -- card decoration ----------------------------------------------------------------------

  /**
   * Adds "Reviewed" + "Comment" controls, the stale banner and the anchored threads to a card.
   * opts: {tools: element to hold the controls (default: card), area: element for banners/threads (default: card)}
   */
  let uidSeq = 0;
  function decorate(card, kind, name, opts = {}) {
    const key = `${kind}:${name}`;
    const path = opts.path || st.spec;
    if (opts.path) watchPath(opts.path);
    const ukey = `${key}#${++uidSeq}`; // composer / note input belong to this one card instance
    card.dataset.noteKey = key;
    if (card._noteRefresh) cardRefreshers.delete(card._noteRefresh);
    const box = h("input", { type: "checkbox", "aria-label": `Mark ${KIND_WORD[kind]} ${name} as reviewed` });
    const toggle = h("label.n-mark", { title: "Check off what you have reviewed. If the spec changes it later, it comes back." }, box, h("span", "Reviewed"));
    const cbtn = h("button.btn.sm.ghost.n-cbtn", { type: "button", title: `Comment on ${KIND_WORD[kind]} ${name} (the agent editing the spec can read and reply)` }, "💬 Comment");
    const tools = h("span.n-tools", toggle, cbtn);
    for (const el of [toggle, cbtn, box]) el.addEventListener("click", (ev) => ev.stopPropagation());
    box.addEventListener("change", () => {
      if (box.checked) { st.noting.add(ukey); setMark(kind, name, true, undefined, path); } else setMark(kind, name, false, undefined, path);
    });
    cbtn.addEventListener("click", (ev) => { ev.preventDefault(); st.composing.add(ukey); refreshAll(); });
    (opts.tools || card).append(tools);
    const area = h("div.n-area");
    // Inside a <summary>, clicks on text would toggle the card; keep them for the controls.
    area.addEventListener("click", (ev) => { if (!ev.target.closest("button, a, input, textarea, label, summary")) ev.preventDefault(); ev.stopPropagation(); });
    area.addEventListener("keydown", (ev) => ev.stopPropagation());
    area.addEventListener("keyup", (ev) => ev.stopPropagation());
    (opts.area || card).append(area);

    const refresh = () => {
      if (card.isConnected) card._seen = true; else if (card._seen) return false;
      const m = markOf(kind, name, path);
      const reviewed = !!m && m.state === "reviewed";
      const stale = !!m && m.state === "stale";
      box.checked = reviewed;
      card.classList.toggle("is-reviewed", reviewed);
      card.classList.toggle("is-stale", stale);
      const threads = st.threads.filter((t) => anchorKey(t.anchor) === key && (t._path || st.spec) === path);
      const open = threads.filter((t) => t.status !== "resolved").length;
      cbtn.textContent = threads.length ? `💬 ${threads.length}${open ? ` (${open} open)` : ""}` : "💬 Comment";
      clear(area);
      if (stale) {
        area.append(h("div.n-stale",
          h("div.n-stale-head", h("strong", "Changed since you reviewed it"), h("span.small", ` (reviewed ${when(m.reviewed_at)})`), h("span.grow"),
            h("button.btn.sm", { type: "button", onclick: () => setMark(kind, name, true, m.note || undefined, path) }, "Mark reviewed again"),
            h("button.btn.sm.ghost", { type: "button", onclick: () => setMark(kind, name, false, undefined, path) }, "Clear")),
          h("div.small", "These definitions changed (they are this rule/step or helpers it uses):"),
          diffBlock(m.changed)));
      }
      if (reviewed) {
        if (st.noting.has(ukey)) {
          const inp = h("input.n-note-input", { type: "text", maxLength: 500, placeholder: "Optional note (why it looks right)…", value: m.note || "" });
          const save = () => { st.noting.delete(ukey); if (inp.value.trim() !== (m.note || "")) setMark(kind, name, true, inp.value.trim(), path); else refreshAll(); };
          inp.addEventListener("keydown", (ev) => { if (ev.key === "Enter") save(); if (ev.key === "Escape") { st.noting.delete(ukey); refreshAll(); } });
          area.append(h("div.n-reviewed", "✓ Reviewed ", inp, h("button.btn.sm", { type: "button", onclick: save }, "Save note"), h("button.btn.sm.ghost", { type: "button", onclick: () => { st.noting.delete(ukey); refreshAll(); } }, "Skip")));
          setTimeout(() => inp.focus(), 0);
        } else {
          area.append(h("div.n-reviewed", `✓ Reviewed ${when(m.reviewed_at)}`, m.note ? h("span.n-note", ` — “${m.note}”`) : null,
            h("button.linklike.small", { type: "button", onclick: () => { st.noting.add(ukey); refreshAll(); } }, m.note ? " edit note" : " add note")));
        }
      }
      for (const t of threads) area.append(threadEl(t, { loc: ukey }));
      if (st.composing.has(ukey)) area.append(composer(async (text) => { st.composing.delete(ukey); await addThread({ kind, name }, text, path); }, () => { st.composing.delete(ukey); refreshAll(); }, undefined, ukey));
      return true;
    };
    card._noteRefresh = refresh;
    cardRefreshers.add(refresh);
    refresh();
    return card;
  }

  /** Move reviewed cards inside `container` into one collapsed "Reviewed (N)" group at its end. */
  function groupReviewed(container) {
    const group = h("details.n-reviewed-group", h("summary", ""), h("div.n-reviewed-body"));
    const body = group.lastChild;
    container.append(group);
    const refresh = () => {
      if (container.isConnected) group._seen = true; else if (group._seen) return false;
      const cards = [...container.querySelectorAll("[data-note-key]")].filter((c) => !c.parentElement.closest("[data-note-key]"));
      let n = 0;
      for (const c of cards) {
        const inGroup = body.contains(c);
        // keep a card in place while its note box is open, so the reviewer can type the note
        const want = st.hide && c.classList.contains("is-reviewed") && !c.querySelector(".n-note-input");
        if (want) n++;
        if (want && !inGroup) {
          if (!c._ph) c._ph = document.createComment("reviewed card");
          c.before(c._ph);
          body.append(c);
        } else if (!want && inGroup && c._ph && c._ph.isConnected) {
          c._ph.replaceWith(c);
        }
      }
      group.hidden = n === 0;
      group.firstChild.textContent = `Reviewed (${n}) — hidden while you focus on the rest`;
      return true;
    };
    groupRefreshers.add(refresh);
    refresh();
  }

  /** "8 of 15 rules still to review" progress bar; items() → {rules: [...], steps: [...]}. */
  function progress(items) {
    const el = h("div.n-progress");
    const refresh = () => {
      if (el.isConnected) el._seen = true; else if (el._seen) return false;
      const it = items() || {};
      const rules = it.rules || [];
      const steps = it.steps || [];
      const done = (kind, list) => list.filter((n) => isReviewed(kind, n)).length;
      const stale = Object.values(st.marks).filter((m) => m.state === "stale").length;
      const total = rules.length + steps.length;
      const ok = done("rule", rules) + done("step", steps);
      clear(el);
      if (!total) return true;
      const pct = Math.round((100 * ok) / total);
      const hide = h("input", { type: "checkbox", checked: st.hide });
      hide.addEventListener("change", () => { st.hide = hide.checked; localStorage.setItem(HIDE_KEY, st.hide ? "1" : "0"); refreshAll(); });
      const open = st.threads.filter((t) => t.status === "open").length;
      const answered = st.threads.filter((t) => t.status === "answered").length;
      el.append(
        h("div.n-progress-text",
          h("strong", `${rules.length - done("rule", rules)} of ${rules.length} rule${rules.length === 1 ? "" : "s"}`), " still to review",
          steps.length ? [" · ", h("strong", `${steps.length - done("step", steps)} of ${steps.length} step${steps.length === 1 ? "" : "s"}`)] : null,
          stale ? h("span.n-stale-count", ` · ${stale} changed since you reviewed ${stale === 1 ? "it" : "them"}`) : null,
          answered ? h("button.linklike.n-answered-count", { type: "button", onclick: () => openDrawer("answered") }, ` · ${answered} comment${answered === 1 ? "" : "s"} answered by the agent`) : open ? h("span.small.faint", ` · ${open} open comment${open === 1 ? "" : "s"}`) : null,
          h("span.grow"),
          h("label.n-hide", hide, " Hide reviewed")),
        h("div.n-bar", { role: "progressbar", "aria-valuemin": "0", "aria-valuemax": String(total), "aria-valuenow": String(ok), "aria-label": "Review progress" }, h("div.n-bar-fill", { style: { width: `${pct}%` } })));
      return true;
    };
    otherRefreshers.add(refresh);
    refresh();
    return el;
  }

  // -- comments drawer + top-bar button ------------------------------------------------------

  let drawer = null;
  let drawerFilter = "active";
  const topBtn = h("button.btn.ghost#comments-btn", { type: "button", title: "Comment threads with the agent editing the spec" }, "💬 Comments", h("span.n-badge", { hidden: true }));

  function renderTopBtn() {
    const badge = topBtn.lastChild;
    const open = st.threads.filter((t) => t.status === "open").length;
    const answered = st.threads.filter((t) => t.status === "answered").length;
    badge.hidden = !(open + answered);
    badge.textContent = answered ? `${answered} answered` : String(open);
    badge.classList.toggle("answered", answered > 0);
    topBtn.title = `${open} open (waiting for the agent) · ${answered} answered · ${st.threads.length - open - answered} resolved`;
    return true;
  }
  otherRefreshers.add(renderTopBtn);
  topBtn.addEventListener("click", () => (drawer && !drawer.hidden ? closeDrawer() : openDrawer()));

  function mountTopbar() {
    const anchor = document.getElementById("notation-btn");
    if (anchor) anchor.before(topBtn);
    renderTopBtn();
  }

  function closeDrawer() { if (drawer) drawer.hidden = true; topBtn.setAttribute("aria-expanded", "false"); }

  function openDrawer(filter) {
    if (filter) drawerFilter = filter;
    if (!drawer) {
      drawer = h("aside.n-drawer", { role: "complementary", "aria-label": "Comments" });
      document.body.append(drawer);
      drawer.addEventListener("keydown", (ev) => { if (ev.key === "Escape") closeDrawer(); });
      otherRefreshers.add(renderDrawer);
    }
    drawer.hidden = false;
    topBtn.setAttribute("aria-expanded", "true");
    renderDrawer();
  }

  function renderDrawer() {
    if (!drawer || drawer.hidden) return true;
    const c = { open: 0, answered: 0, resolved: 0 };
    for (const t of st.threads) c[t.status] = (c[t.status] || 0) + 1;
    const tabs = [["active", `Needs attention (${c.open + c.answered})`], ["open", `Open (${c.open})`], ["answered", `Answered (${c.answered})`], ["resolved", `Resolved (${c.resolved})`], ["all", `All (${st.threads.length})`]];
    const list = st.threads.filter((t) => drawerFilter === "all" || (drawerFilter === "active" ? t.status !== "resolved" : t.status === drawerFilter));
    // answered first: the agent is waiting for you
    list.sort((a, b) => (a.status === "answered" ? 0 : 1) - (b.status === "answered" ? 0 : 1));
    const key = "spec";
    const scroll = drawer.querySelector(".n-drawer-list");
    const top = scroll ? scroll.scrollTop : 0;
    clear(drawer).append(
      h("div.n-drawer-head", h("h2", "Comments"), h("span.grow"),
        h("button.btn.sm", { type: "button", onclick: (ev) => agentHelp(ev.currentTarget) }, "Set up your agent"),
        h("button.icon-btn", { type: "button", "aria-label": "Close comments", onclick: closeDrawer }, "✕")),
      h("p.small.muted", st.spec ? `On ${st.spec}. Threads are saved next to the spec (.tlaviz/comments.json); the agent replies with “tlaviz comments reply”. New replies appear here automatically.` : "Select a model first."),
      h("div.n-filters", { role: "tablist" }, tabs.map(([k, label]) => h("button.n-filter", { type: "button", role: "tab", "aria-selected": String(k === drawerFilter), class: k === drawerFilter ? "on" : "", onclick: () => { drawerFilter = k; renderDrawer(); } }, label))),
      st.composing.has(key)
        ? composer(async (text) => { st.composing.delete(key); await addThread({ kind: "spec" }, text); }, () => { st.composing.delete(key); renderDrawer(); }, "A comment about the whole spec…", "spec@drawer")
        : h("button.btn.sm", { type: "button", disabled: !st.spec, onclick: () => { st.composing.add(key); renderDrawer(); } }, "+ Comment on the whole spec"),
      h("div.n-drawer-list", list.length ? list.map((t) => threadEl(t, { showAnchor: true })) : h("p.muted", "No comments here.")));
    const sc = drawer.querySelector(".n-drawer-list");
    if (sc) sc.scrollTop = top;
    return true;
  }

  function jumpTo(anchor) {
    if (anchor.kind === "lines") {
      app.setTab("editor");
      const dir = st.spec && st.spec.includes("/") ? st.spec.slice(0, st.spec.lastIndexOf("/") + 1) : "";
      if (app.views.editor && app.views.editor.openAt) app.views.editor.openAt(dir + anchor.file, anchor.start, anchor.end);
      return;
    }
    if (anchor.kind === "spec") return;
    app.setTab("review");
    const key = anchorKey(anchor);
    setTimeout(() => {
      const el = [...document.querySelectorAll("[data-note-key]")].find((e) => e.dataset.noteKey === key && e.offsetParent !== null)
        || [...document.querySelectorAll("[data-note-key]")].find((e) => e.dataset.noteKey === key);
      if (!el) { toast(`${anchorLabel(anchor)} is not shown on this page`, "info"); return; }
      const grp = el.closest("details.n-reviewed-group");
      if (grp) grp.open = true;
      if (el.tagName === "DETAILS") el.open = true;
      el.scrollIntoView({ behavior: "smooth", block: "center" });
      el.classList.add("n-flash");
      setTimeout(() => el.classList.remove("n-flash"), 1600);
    }, 60);
  }

  async function agentHelp(anchor) {
    let text = "";
    try { text = (await get("/api/comments/agent-instructions")).text || ""; } catch (e) { text = `Could not load: ${e.message}`; }
    openPopover(anchor, "Set up your agent", () => {
      const pre = h("pre.n-instructions", text);
      const copy = h("button.btn.sm.primary", { type: "button" }, "Copy");
      copy.addEventListener("click", async () => {
        try { await navigator.clipboard.writeText(text); copy.textContent = "Copied ✓"; } catch {
          const r = document.createRange(); r.selectNodeContents(pre); const s = getSelection(); s.removeAllRanges(); s.addRange(r); copy.textContent = "Press Ctrl+C";
        }
      });
      return h("div",
        h("p", "Paste this into ", h("code", ".github/copilot-instructions.md"), " (or your agent's instructions file) in the repository with the spec. The agent then reads your comments with ", h("code", "tlaviz comments list"), " and replies with ", h("code", "tlaviz comments reply"), "; replies show up here within a few seconds."),
        h("div.row", h("span.grow"), copy), pre);
    });
  }

  // -- sidebar: "7/15 reviewed" per setup ---------------------------------------------------

  let setupsFor = null;
  let setupsList = [];
  async function updateSidebarCounts() {
    if (!st.spec || st.spec.startsWith("@induced/")) return;
    if (setupsFor !== st.spec) {
      setupsFor = st.spec;
      setupsList = [];
      try { setupsList = (await post("/api/setups", { path: st.spec })).setups || []; } catch { setupsList = []; }
    }
    const counts = new Map();
    for (const s of setupsList) {
      const rules = [...new Set([...(s.invariants || []), ...(s.properties || [])])];
      if (!rules.length) continue;
      counts.set(`${st.spec}|${s.cfg}`, `${rules.filter((r) => isReviewed("rule", r)).length}/${rules.length} reviewed`);
    }
    app.reviewCounts = counts;
    app.renderTree();
  }

  /** Threads anchored to line ranges of `file` (basename), for editor gutter markers. */
  const lineThreads = (file) => st.threads.filter((t) => t.anchor.kind === "lines" && t.anchor.file === file);

  return {
    load, decorate, watchPath, groupReviewed, progress, mountTopbar, openDrawer, addThread, lineThreads, threadEl, jumpTo,
    onChange: (fn) => otherRefreshers.add(() => { fn(); return true; }),
    get spec() { return st.spec; },
    isReviewed, markOf,
  };
}

export { highlightTla };
