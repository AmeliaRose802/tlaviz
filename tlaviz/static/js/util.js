// Small DOM / misc helpers shared by all views.

/** Create an element: h("div.cls#id", {attrs/props/on*}, ...children). */
export function h(tag, attrs, ...children) {
  const m = /^([a-z0-9-]+)?((?:[.#][\w-]+)*)$/i.exec(tag);
  const el = document.createElement((m && m[1]) || "div");
  if (m && m[2]) {
    for (const part of m[2].match(/[.#][\w-]+/g)) {
      if (part[0] === ".") el.classList.add(part.slice(1));
      else el.id = part.slice(1);
    }
  }
  if (attrs && (typeof attrs !== "object" || attrs instanceof Node || Array.isArray(attrs))) {
    children.unshift(attrs);
    attrs = null;
  }
  for (const [k, v] of Object.entries(attrs || {})) {
    if (v === undefined || v === null || v === false) continue;
    if (k.startsWith("on") && typeof v === "function") el.addEventListener(k.slice(2).toLowerCase(), v);
    else if (k === "class") el.className = [el.className, v].filter(Boolean).join(" ");
    else if (k === "style" && typeof v === "object") Object.assign(el.style, v);
    else if (k === "dataset") Object.assign(el.dataset, v);
    else if (k in el && !k.includes("-") && k !== "list" && k !== "form" && typeof v !== "string") el[k] = v;
    else el.setAttribute(k, v === true ? "" : String(v));
  }
  append(el, children);
  return el;
}

export function append(el, children) {
  for (const c of children.flat(Infinity)) {
    if (c === null || c === undefined || c === false) continue;
    el.append(c instanceof Node ? c : document.createTextNode(String(c)));
  }
  return el;
}

export const $ = (sel, root = document) => root.querySelector(sel);
export const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));

export function clear(el) {
  while (el.firstChild) el.removeChild(el.firstChild);
  return el;
}

export function debounce(fn, ms) {
  let t;
  return (...args) => {
    clearTimeout(t);
    t = setTimeout(() => fn(...args), ms);
  };
}

export function toast(message, kind = "info", ms = 4500) {
  const box = document.getElementById("toasts");
  const el = h("div.toast", { class: kind, role: kind === "error" ? "alert" : "status" }, message);
  box.append(el);
  setTimeout(() => el.remove(), ms);
  el.addEventListener("click", () => el.remove());
}

export function setStatus(msg) {
  const el = document.getElementById("status-msg");
  if (el) el.textContent = msg || "";
}

export function fmtInt(n) {
  return n === null || n === undefined ? "–" : Number(n).toLocaleString();
}

export function fmtDuration(sec) {
  if (sec === null || sec === undefined || isNaN(sec)) return "–";
  if (sec < 1) return `${Math.round(sec * 1000)} ms`;
  if (sec < 60) return `${sec.toFixed(1)} s`;
  const m = Math.floor(sec / 60);
  return `${m}m ${Math.round(sec - m * 60)}s`;
}

export function fmtTime(ts) {
  return new Date(ts * 1000).toLocaleTimeString();
}

export function basename(p) {
  return p.split("/").pop();
}

export function dirname(p) {
  const i = p.lastIndexOf("/");
  return i < 0 ? "" : p.slice(0, i);
}

export function stem(p) {
  return basename(p).replace(/\.[^.]*$/, "");
}

export function joinPath(dir, name) {
  return dir ? `${dir}/${name}` : name;
}

export async function copyText(text) {
  try {
    await navigator.clipboard.writeText(text);
    toast("Copied to clipboard", "ok", 1500);
  } catch {
    toast("Copy failed (clipboard unavailable)", "error");
  }
}

export function download(filename, text, type = "text/plain") {
  const url = URL.createObjectURL(new Blob([text], { type }));
  const a = h("a", { href: url, download: filename });
  document.body.append(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

/** Is the keyboard event target an editable field (so global shortcuts must not fire)? */
export function isTyping(ev) {
  const t = ev.target;
  if (!t || !t.closest) return false;
  return !!t.closest("input, textarea, select, [contenteditable=''], [contenteditable='true'], .CodeMirror");
}

/** Stable short action name ("a1(0)" -> "a1"). */
export function actionBase(name) {
  if (!name) return name;
  return String(name).replace(/\s.*$/s, "").replace(/\(.*$/s, "");
}

/** Simple event emitter. */
export class Emitter {
  constructor() { this.handlers = {}; }
  on(ev, fn) { (this.handlers[ev] ||= []).push(fn); return () => this.off(ev, fn); }
  off(ev, fn) { this.handlers[ev] = (this.handlers[ev] || []).filter((f) => f !== fn); }
  emit(ev, ...args) { for (const fn of this.handlers[ev] || []) { try { fn(...args); } catch (e) { console.error(e); } } }
}
