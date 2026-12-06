// Markdown (marked + DOMPurify) and Mermaid rendering, plus a full-screen pan/zoom viewer.
import { h, clear, copyText, download, toast } from "./util.js";

let mermaidPromise = null;
let mermaidTheme = null;
let queue = Promise.resolve();
let counter = 0;

export function isDarkTheme() {
  const t = document.documentElement.getAttribute("data-theme");
  if (t === "dark") return true;
  if (t === "light") return false;
  return window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches;
}

function loadScript(src) {
  return new Promise((resolve, reject) => {
    const s = document.createElement("script");
    s.src = src;
    s.onload = resolve;
    s.onerror = () => reject(new Error(`failed to load ${src}`));
    document.head.append(s);
  });
}

export function loadMermaid() {
  if (!mermaidPromise) {
    mermaidPromise = loadScript("/static/vendor/mermaid/mermaid.min.js").then(() => window.mermaid);
  }
  return mermaidPromise.then((m) => {
    const theme = isDarkTheme() ? "dark" : "default";
    if (theme !== mermaidTheme) {
      m.initialize({
        startOnLoad: false,
        theme,
        securityLevel: "strict",
        maxTextSize: 500000,
        maxEdges: 5000,
        fontFamily: getComputedStyle(document.body).fontFamily,
        flowchart: { useMaxWidth: true, htmlLabels: true },
        sequence: { useMaxWidth: true, showSequenceNumbers: false },
        stateDiagram: { useMaxWidth: true },
      });
      mermaidTheme = theme;
    }
    return m;
  });
}

/** Render Mermaid source to an SVG string (serialized; mermaid is not re-entrant). */
export function renderMermaidSvg(src) {
  const job = queue.then(async () => {
    const mermaid = await loadMermaid();
    const id = `mmd-${++counter}`;
    try {
      const { svg } = await mermaid.render(id, src);
      return svg;
    } finally {
      for (const stray of [document.getElementById(id), document.getElementById("d" + id)]) {
        if (stray && !stray.closest(".diagram, .viewer")) stray.remove();
      }
    }
  });
  queue = job.catch(() => {});
  return job;
}

/** A diagram "figure" with tools (full screen, source, copy, download) and error fallback. */
export function createDiagram(src, { title = "diagram", natural = false } = {}) {
  const body = h("div.diagram-body", h("div.diagram-pending", h("span.spinner"), "Rendering diagram…"));
  const source = h("pre.diagram-source", { hidden: true }, src);
  const fig = h("figure.diagram", { class: natural ? "natural" : "", role: "group", "aria-label": title });
  let svgText = null;
  const tools = h(
    "div.diagram-tools",
    h("button.btn.sm", { title: "Open full screen (zoom & pan)", onclick: () => svgText && openViewer(svgText, title) }, "⤢ Zoom"),
    h("button.btn.sm", { title: "Show Mermaid source", onclick: () => { source.hidden = !source.hidden; } }, "</>"),
    h("button.btn.sm", { title: "Copy Mermaid source", onclick: () => copyText(src) }, "⧉"),
    h("button.btn.sm", { title: "Download SVG", onclick: () => svgText && download(`${title.replace(/[^\w.-]+/g, "_")}.svg`, svgText, "image/svg+xml") }, "⬇"),
  );
  fig.append(tools, body, source);
  fig.dataset.src = src;
  const done = renderMermaidSvg(src).then(
    (svg) => {
      svgText = svg;
      body.innerHTML = svg;
      const el = body.querySelector("svg");
      if (el) {
        el.addEventListener("dblclick", () => openViewer(svgText, title));
        el.setAttribute("role", "img");
        el.setAttribute("aria-label", title);
      }
      fig.classList.add("rendered");
    },
    (err) => {
      fig.classList.add("failed");
      clear(body).append(
        h("div.diagram-error", h("div.error-msg", "⚠ Mermaid could not render this diagram: " + String((err && err.message) || err))),
      );
      source.hidden = false;
    },
  );
  fig.rendered = done;
  return fig;
}

/** GitHub-style heading slug. */
export function slugify(text, used) {
  let base = text.trim().toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, "").replace(/\s/g, "-");
  if (!base) base = "section";
  let slug = base;
  let i = 1;
  while (used.has(slug)) slug = `${base}-${i++}`;
  used.add(slug);
  return slug;
}

/**
 * Render Markdown into `container`.  Mermaid code blocks become diagrams.
 * Returns {headings: [{el, level, text, id}], diagrams: [fig]}.
 */
export function renderMarkdown(container, md) {
  const html = window.marked.parse(md, { gfm: true, breaks: false });
  const clean = window.DOMPurify.sanitize(html, { ADD_ATTR: ["target"], FORBID_TAGS: ["style", "form", "input", "button"] });
  container.innerHTML = clean;
  const used = new Set();
  // Respect explicit anchors (e.g. <a id="...">) so in-document links keep working.
  for (const el of container.querySelectorAll("[id]")) used.add(el.id);
  const headings = [];
  for (const el of container.querySelectorAll("h1, h2, h3, h4")) {
    if (!el.id) el.id = slugify(el.textContent, used);
    headings.push({ el, level: Number(el.tagName[1]), text: el.textContent.trim(), id: el.id });
  }
  const diagrams = [];
  for (const code of container.querySelectorAll("pre > code.language-mermaid")) {
    const pre = code.parentElement;
    const prevHeading = findPrevHeading(pre, headings);
    const fig = createDiagram(code.textContent, { title: prevHeading ? prevHeading.text : "diagram" });
    pre.replaceWith(fig);
    diagrams.push(fig);
  }
  for (const a of container.querySelectorAll("a[href]")) {
    const href = a.getAttribute("href");
    if (href.startsWith("#")) {
      a.addEventListener("click", (ev) => {
        ev.preventDefault();
        const id = decodeURIComponent(href.slice(1));
        const target = container.querySelector(`[id="${CSS.escape(id)}"]`) || container.querySelector(`[name="${CSS.escape(id)}"]`);
        if (target) scrollToEl(target);
      });
    } else if (/^https?:/i.test(href)) {
      a.target = "_blank";
      a.rel = "noopener noreferrer";
    }
  }
  return { headings, diagrams };
}

function findPrevHeading(node, headings) {
  let best = null;
  for (const hd of headings) {
    if (hd.el.compareDocumentPosition(node) & Node.DOCUMENT_POSITION_FOLLOWING) best = hd;
  }
  return best;
}

export function scrollToEl(el) {
  el.scrollIntoView({ behavior: "smooth", block: "start" });
  el.classList.remove("flash");
  void el.offsetWidth;
  el.classList.add("flash");
}

// ---------------------------------------------------------------------------
// Full-screen pan/zoom viewer
// ---------------------------------------------------------------------------

export function openViewer(svgText, title = "diagram") {
  const content = h("div.viewer-content");
  content.innerHTML = svgText;
  const svg = content.querySelector("svg");
  if (!svg) return;
  const vb = svg.viewBox && svg.viewBox.baseVal;
  let w = vb && vb.width ? vb.width : svg.getBoundingClientRect().width || 800;
  let hgt = vb && vb.height ? vb.height : svg.getBoundingClientRect().height || 600;
  svg.removeAttribute("style");
  svg.setAttribute("width", w);
  svg.setAttribute("height", hgt);
  const stage = h("div.viewer-stage", { tabIndex: 0, "aria-label": "Diagram (drag to pan, wheel to zoom)" }, content);
  let s = 1, x = 0, y = 0;
  const apply = () => { content.style.transform = `translate(${x}px, ${y}px) scale(${s})`; label.textContent = `${Math.round(s * 100)}%`; };
  const fit = () => {
    const r = stage.getBoundingClientRect();
    s = Math.min((r.width - 40) / w, (r.height - 40) / hgt, 4);
    x = (r.width - w * s) / 2;
    y = (r.height - hgt * s) / 2;
    apply();
  };
  const zoomAt = (factor, cx, cy) => {
    const ns = Math.min(Math.max(s * factor, 0.05), 20);
    x = cx - ((cx - x) * ns) / s;
    y = cy - ((cy - y) * ns) / s;
    s = ns;
    apply();
  };
  const center = () => { const r = stage.getBoundingClientRect(); return [r.width / 2, r.height / 2]; };
  const label = h("span.muted.small", "100%");
  const close = () => { overlay.remove(); document.removeEventListener("keydown", onKey, true); if (prevFocus) prevFocus.focus(); };
  const onKey = (ev) => {
    if (ev.key === "Escape") { ev.preventDefault(); ev.stopPropagation(); close(); }
    else if (ev.key === "+" || ev.key === "=") zoomAt(1.25, ...center());
    else if (ev.key === "-") zoomAt(0.8, ...center());
    else if (ev.key === "0") fit();
  };
  const overlay = h(
    "div.viewer",
    { role: "dialog", "aria-modal": "true", "aria-label": title },
    h(
      "div.viewer-bar",
      h("strong", title),
      h("span.grow"),
      h("button.btn.sm", { onclick: () => zoomAt(0.8, ...center()), title: "Zoom out (-)" }, "−"),
      label,
      h("button.btn.sm", { onclick: () => zoomAt(1.25, ...center()), title: "Zoom in (+)" }, "+"),
      h("button.btn.sm", { onclick: fit, title: "Fit (0)" }, "Fit"),
      h("button.btn.sm", { onclick: () => { s = 1; x = 20; y = 20; apply(); }, title: "Actual size" }, "1:1"),
      h("button.btn.sm", { onclick: () => download(`${title.replace(/[^\w.-]+/g, "_")}.svg`, svgText, "image/svg+xml") }, "⬇ SVG"),
      h("button.btn.sm", { onclick: close, title: "Close (Esc)" }, "✕ Close"),
    ),
    stage,
  );
  const prevFocus = document.activeElement;
  document.body.append(overlay);
  document.addEventListener("keydown", onKey, true);
  stage.focus();
  stage.addEventListener("wheel", (ev) => {
    ev.preventDefault();
    const r = stage.getBoundingClientRect();
    zoomAt(Math.exp(-ev.deltaY * 0.0015), ev.clientX - r.left, ev.clientY - r.top);
  }, { passive: false });
  let drag = null;
  stage.addEventListener("pointerdown", (ev) => { drag = { px: ev.clientX, py: ev.clientY, x, y }; stage.setPointerCapture(ev.pointerId); stage.classList.add("dragging"); });
  stage.addEventListener("pointermove", (ev) => { if (!drag) return; x = drag.x + ev.clientX - drag.px; y = drag.y + ev.clientY - drag.py; apply(); });
  const end = () => { drag = null; stage.classList.remove("dragging"); };
  stage.addEventListener("pointerup", end);
  stage.addEventListener("pointercancel", end);
  requestAnimationFrame(fit);
  if (!svgText) toast("Nothing to show", "error");
}
