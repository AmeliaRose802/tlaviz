"""Local HTTP server for the tlaviz interactive web app.

Stdlib only (``http.server``).  Serves the single page UI from
``tlaviz/static`` and a small JSON API (documented in ``docs/architecture.md``)
to list/read/write specs, analyze them, run TLC as background jobs, compute
state graphs and step through states interactively.

Security model: the server is meant to run on ``127.0.0.1``.  Because it can
write files and spawn TLC, every request must carry a ``Host`` header naming
the bound host (DNS-rebinding protection) and every mutating request
(``POST``/``PUT``) must be a same-origin ``application/json`` request
(CSRF protection: cross-site forms cannot send JSON without a CORS preflight,
which this server never grants).  All file paths are relative to the workspace
root and are resolved (following symlinks) before use; anything escaping the
root is rejected.
"""

from __future__ import annotations

import collections
import importlib
import json
import shutil
import mimetypes
import os
import re
import threading
import time
import traceback
import uuid
import webbrowser
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Callable
from urllib.parse import parse_qs, quote, urlsplit

from . import __version__
from .ir import to_jsonable

STATIC_DIR = Path(__file__).resolve().parent / "static"

MAX_BODY = 16 * 1024 * 1024
MAX_JOB_OUTPUT = 4 * 1024 * 1024
MAX_JOBS = 50
MAX_FILES = 5000
WRITABLE_SUFFIXES = {".tla", ".cfg", ".md"}
LISTED_KINDS = {".tla": "tla", ".cfg": "cfg", ".md": "md"}
SKIP_DIRS = {"node_modules", "__pycache__", "states", "venv"}
LOOPBACK_HOSTS = {"127.0.0.1", "localhost", "::1"}

MIME_OVERRIDES = {
    ".js": "text/javascript; charset=utf-8",
    ".mjs": "text/javascript; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".html": "text/html; charset=utf-8",
    ".svg": "image/svg+xml",
    ".json": "application/json",
    ".map": "application/json",
    ".woff2": "font/woff2",
    ".woff": "font/woff",
    ".ttf": "font/ttf",
    ".png": "image/png",
    ".ico": "image/x-icon",
    ".txt": "text/plain; charset=utf-8",
    ".md": "text/markdown; charset=utf-8",
}

CSP = (
    "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; "
    "img-src 'self' data: blob:; font-src 'self' data:; connect-src 'self'; "
    "object-src 'none'; base-uri 'none'; frame-ancestors 'none'; form-action 'none'"
)


class ApiError(Exception):
    def __init__(self, status: int, message: str, **extra: Any) -> None:
        super().__init__(message)
        self.status = status
        self.message = message
        self.extra = extra


def _module(name: str):
    """Import ``tlaviz.<name>`` lazily; raise a 501 ApiError if it is unavailable."""
    try:
        return importlib.import_module(f"tlaviz.{name}")
    except ImportError as exc:
        # Only treat "this module is missing" as 501; real import errors inside an
        # existing module are bugs and must surface as such.
        missing = getattr(exc, "name", None) or ""
        if missing == f"tlaviz.{name}" or missing.startswith("tlaviz."):
            raise ApiError(501, f"tlaviz.{name} is not available yet: {exc}") from exc
        raise ApiError(500, f"tlaviz.{name} failed to import: {exc}") from exc


def _func(module: str, name: str) -> Callable[..., Any]:
    mod = _module(module)
    fn = getattr(mod, name, None)
    if fn is None:
        raise ApiError(501, f"tlaviz.{module}.{name} is not implemented yet")
    return fn


def _tool_error(exc: Exception) -> ApiError:
    try:
        from .tools import ToolNotFound
    except ImportError:  # pragma: no cover
        ToolNotFound = ()  # type: ignore[assignment]
    if isinstance(exc, ApiError):
        return exc
    if ToolNotFound and isinstance(exc, ToolNotFound):
        return ApiError(503, str(exc))
    return ApiError(500, f"{type(exc).__name__}: {exc}", traceback=traceback.format_exc(limit=8))


class LRU:
    def __init__(self, size: int) -> None:
        self.size = size
        self.data: collections.OrderedDict[Any, Any] = collections.OrderedDict()
        self.lock = threading.Lock()

    def get(self, key: Any) -> Any:
        with self.lock:
            if key in self.data:
                self.data.move_to_end(key)
                return self.data[key]
        return None

    def put(self, key: Any, value: Any) -> None:
        with self.lock:
            self.data[key] = value
            self.data.move_to_end(key)
            while len(self.data) > self.size:
                self.data.popitem(last=False)


class Job:
    def __init__(self, kind: str, params: dict[str, Any]) -> None:
        self.id = uuid.uuid4().hex[:12]
        self.kind = kind
        self.params = params
        self.state = "running"
        self.result: Any = None
        self.markdown: str | None = None
        self.mermaid: str | None = None
        self.error: str | None = None
        self.extra: dict[str, Any] = {}
        self.progress: list[str] = []
        self.created = time.time()
        self.finished: float | None = None
        self.cancel_event = threading.Event()
        self._chunks: list[str] = []
        self._len = 0
        self._dropped = 0  # characters dropped from the head when output got too big
        self._lock = threading.Lock()

    def append(self, text: str) -> None:
        if not text:
            return
        with self._lock:
            self._chunks.append(text)
            self._len += len(text)
            if self._len - self._dropped > MAX_JOB_OUTPUT:
                full = "".join(self._chunks)
                keep = full[-MAX_JOB_OUTPUT // 2 :]
                self._dropped += len(full) - len(keep)
                self._chunks = [keep]

    def output(self, since: int = 0) -> tuple[str, int, bool]:
        """Return (text since offset, total length, truncated?)."""
        with self._lock:
            full = "".join(self._chunks)
            self._chunks = [full] if full else []
            total = self._len
            start = max(since, self._dropped) - self._dropped
            return full[start:], total, since < self._dropped

    def to_json(self, since: int = 0) -> dict[str, Any]:
        text, total, truncated = self.output(since)
        return {
            "id": self.id,
            "kind": self.kind,
            "state": self.state,
            "params": self.params,
            "output": text,
            "output_offset": since,
            "output_length": total,
            "output_truncated": truncated,
            "result": to_jsonable(self.result) if self.result is not None else None,
            "markdown": self.markdown,
            "mermaid": self.mermaid,
            "error": self.error,
            "progress": list(self.progress),
            **self.extra,
            "created": self.created,
            "finished": self.finished,
            "elapsed": (self.finished or time.time()) - self.created,
        }


class Workspace:
    """Workspace root + caches + job registry shared by all request handlers."""

    def __init__(self, root: str | os.PathLike[str]) -> None:
        self.root = Path(root).resolve()
        if not self.root.is_dir():
            raise NotADirectoryError(str(self.root))
        self.jobs: collections.OrderedDict[str, Job] = collections.OrderedDict()
        self.jobs_lock = threading.Lock()
        self.analysis_cache = LRU(32)
        self.explore_cache = LRU(2048)
        self.graph_cache = LRU(8)
        self._key_locks: dict[Any, threading.Lock] = {}
        self._key_locks_lock = threading.Lock()
        self._health: dict[str, Any] | None = None
        self._health_lock = threading.Lock()
        # Generated "induced" models (abstract spec + the implementation's constants) live outside
        # the user's folder; they are addressed as virtual paths "@induced/<key>/<file>" (read-only).
        import hashlib

        self.induced_root = Path(os.environ.get("TLAVIZ_CACHE", Path.home() / ".cache" / "tlaviz")) / "induced" / hashlib.sha1(str(self.root).encode()).hexdigest()[:10]
        self.induced: dict[str, Path] = {}
        # Latest model-check / review / proof results, reused by /api/guarantees.
        # key (spec, cfg) -> {"sig", "result", "time"};  proof path -> {"sig", "report", "time"}
        self.results: dict[tuple[str, str], dict[str, Any]] = {}
        self.proof_results: dict[str, dict[str, Any]] = {}
        self.results_lock = threading.Lock()
        self.induced_lock = threading.Lock()
        # Stale-while-revalidate for the page's main reads: family (key minus the folder signature)
        # -> latest value, so an edit on disk never makes the page wait for a fresh analysis.
        self._latest: dict[Any, Any] = {}
        self._refreshing: set[Any] = set()
        self._refresh_errors: dict[Any, BaseException] = {}
        self._refresh_lock = threading.Lock()
        self.stale_reads: set[str] = set()  # specs whose last marks/comments read used a stale analysis

    # -- paths -----------------------------------------------------------------

    def resolve(self, rel: Any, *, must_exist: bool = True, suffixes: set[str] | None = None) -> Path:
        if not isinstance(rel, str) or not rel.strip():
            raise ApiError(400, "missing or invalid 'path'")
        if "\x00" in rel:
            raise ApiError(400, "invalid path")
        rel_norm = rel.replace("\\", "/")
        if rel_norm.startswith("@induced/"):
            parts = rel_norm.split("/")
            if len(parts) != 3 or parts[1] not in self.induced or parts[2] in ("", ".", ".."):
                raise ApiError(404, f"unknown generated model: {rel} (it may have been created by an earlier server run)")
            target = (self.induced[parts[1]] / parts[2]).resolve()
            if target.parent != self.induced[parts[1]].resolve():
                raise ApiError(403, "invalid generated-model path")
            if suffixes is not None and target.suffix.lower() not in suffixes:
                raise ApiError(403, f"only {', '.join(sorted(suffixes))} files are allowed here: {rel}")
            if must_exist and not target.is_file():
                raise ApiError(404, f"file not found: {rel}")
            return target
        if rel_norm.startswith("/") or re.match(r"^[A-Za-z]:", rel_norm) or os.path.isabs(rel):
            raise ApiError(403, f"absolute paths are not allowed: {rel}")
        if any(part == ".." for part in rel_norm.split("/")):
            raise ApiError(403, f"path escapes the workspace root: {rel}")
        target = (self.root / rel_norm).resolve()
        if target != self.root and self.root not in target.parents:
            raise ApiError(403, f"path escapes the workspace root: {rel}")
        if suffixes is not None and target.suffix.lower() not in suffixes:
            raise ApiError(403, f"only {', '.join(sorted(suffixes))} files are allowed here: {rel}")
        if must_exist and not target.is_file():
            raise ApiError(404, f"file not found: {rel}")
        return target

    def rel(self, path: Path | str) -> str:
        p = Path(path).resolve()
        for key, d in self.induced.items():
            if p.parent == d.resolve():
                return f"@induced/{key}/{p.name}"
        return p.relative_to(self.root).as_posix()

    def remember_result(self, spec: Path, cfg: Path | None, result: Any) -> None:
        if cfg is None or result is None:
            return
        status = getattr(getattr(result, "tlc", result), "status", None)
        if status == "cancelled":
            return
        with self.results_lock:
            self.results[(str(spec), str(cfg))] = {"sig": self.dir_signature(spec), "result": result, "time": time.time()}

    def latest_result(self, spec: Path, cfg: Path) -> dict[str, Any] | None:
        with self.results_lock:
            hit = self.results.get((str(spec), str(cfg)))
        if hit and hit["sig"] == self.dir_signature(spec):
            return hit
        return None

    def is_induced(self, path: Path) -> bool:
        return any(path.resolve().parent == d.resolve() for d in self.induced.values())

    def list_files(self) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for dirpath, dirnames, filenames in os.walk(self.root, followlinks=False):
            dirnames[:] = sorted(
                d for d in dirnames if not d.startswith(".") and d not in SKIP_DIRS and not d.endswith(".toolbox")
            )
            for name in sorted(filenames):
                kind = LISTED_KINDS.get(Path(name).suffix.lower())
                if kind is None or name.startswith("."):
                    continue
                full = Path(dirpath) / name
                try:
                    resolved = full.resolve()
                    if self.root not in resolved.parents:
                        continue  # symlink pointing outside the root
                    st = resolved.stat()
                except OSError:
                    continue
                out.append(
                    {
                        "path": full.relative_to(self.root).as_posix(),
                        "kind": kind,
                        "size": st.st_size,
                        "mtime": st.st_mtime,
                    }
                )
                if len(out) >= MAX_FILES:
                    return out
        return out

    def default_cfg(self, spec: Path) -> Path | None:
        try:
            fn = _func("analyze", "default_cfg")
            found = fn(str(spec))
            if found:
                p = Path(found).resolve()
                return p if p.is_file() else None
            return None
        except ApiError:
            pass
        candidate = spec.with_suffix(".cfg")
        return candidate if candidate.is_file() else None

    def spec_and_cfg(self, body: dict[str, Any]) -> tuple[Path, Path | None]:
        src = body.get("induced_from")
        if isinstance(src, dict):
            info = _induced(self, src, body.get("path"))
            return self.resolve(info["path"], suffixes={".tla"}), self.resolve(info["cfg"], suffixes={".cfg"})
        spec = self.resolve(body.get("path"), suffixes={".tla"})
        cfg_rel = body.get("cfg")
        if cfg_rel in (None, ""):
            cfg = self.default_cfg(spec)
        else:
            cfg = self.resolve(cfg_rel, suffixes={".cfg"})
        return spec, cfg

    def dir_signature(self, spec: Path) -> tuple:
        """mtimes/sizes of every .tla/.cfg next to the spec (any change invalidates caches)."""
        sig = []
        try:
            for entry in sorted(os.scandir(spec.parent), key=lambda e: e.name):
                if entry.name.endswith((".tla", ".cfg")) and entry.is_file():
                    st = entry.stat()
                    sig.append((entry.name, st.st_mtime_ns, st.st_size))
        except OSError:
            pass
        return tuple(sig)

    def key_lock(self, key: Any) -> threading.Lock:
        with self._key_locks_lock:
            lock = self._key_locks.get(key)
            if lock is None:
                if len(self._key_locks) > 512:
                    self._key_locks.clear()
                lock = self._key_locks[key] = threading.Lock()
            return lock

    def cached(self, cache: LRU, key: Any, compute: Callable[[], Any], *, family: Any = None) -> tuple[Any, Any]:
        """Cached value of ``key``; computes it at most once at a time per key.

        With ``family`` (the key without the folder signature) a request never waits for a
        recomputation when an older value exists: it gets that value (hit flag ``"stale"``) while
        the fresh one is computed in the background."""
        hit = cache.get(key)
        if hit is not None:
            if family is not None:
                with self._refresh_lock:
                    self._latest[family] = hit
            return hit, True
        if family is not None:
            with self._refresh_lock:
                prev = self._latest.get(family)
                err = self._refresh_errors.pop(key, None)
            if prev is not None and err is None:
                self._refresh_async(cache, key, compute, family)
                return prev, "stale"
        with self.key_lock(key):
            hit = cache.get(key)
            if hit is not None:
                return hit, True
            value = compute()
            cache.put(key, value)
            if family is not None:
                with self._refresh_lock:
                    self._latest[family] = value
            return value, False

    def _refresh_async(self, cache: LRU, key: Any, compute: Callable[[], Any], family: Any) -> None:
        with self._refresh_lock:
            if key in self._refreshing:
                return
            self._refreshing.add(key)

        def work() -> None:
            try:
                with self.key_lock(key):
                    if cache.get(key) is None:
                        value = compute()
                        cache.put(key, value)
                        with self._refresh_lock:
                            self._latest[family] = value
            except BaseException as exc:  # noqa: BLE001 - surfaced by the next request for this key
                with self._refresh_lock:
                    self._refresh_errors[key] = exc
            finally:
                with self._refresh_lock:
                    self._refreshing.discard(key)

        threading.Thread(target=work, name="tlaviz-refresh", daemon=True).start()

    def is_fresh(self, cache: LRU, key: Any) -> bool:
        return cache.get(key) is not None

    def changes_token(self, spec: Path) -> str:
        """Fingerprint of the spec folder's .tla/.cfg files (changes whenever one is edited)."""
        import hashlib

        return hashlib.sha1(repr(self.dir_signature(spec)).encode()).hexdigest()[:16]

    # -- jobs ------------------------------------------------------------------

    def add_job(self, job: Job) -> None:
        with self.jobs_lock:
            self.jobs[job.id] = job
            while len(self.jobs) > MAX_JOBS:
                for jid, j in list(self.jobs.items()):
                    if j.state != "running":
                        del self.jobs[jid]
                        break
                else:
                    break

    def get_job(self, jid: str) -> Job:
        with self.jobs_lock:
            job = self.jobs.get(jid)
        if job is None:
            raise ApiError(404, f"no such job: {jid}")
        return job

    def cancel_all(self) -> None:
        with self.jobs_lock:
            for job in self.jobs.values():
                job.cancel_event.set()

    # -- health ----------------------------------------------------------------

    def health(self, refresh: bool = False) -> dict[str, Any]:
        with self._health_lock:
            if self._health is not None and not refresh:
                return self._health
            from . import tools

            info: dict[str, Any] = {"tlaviz": __version__, "root": str(self.root)}
            java: dict[str, Any] = {"ok": False}
            try:
                java["path"] = tools.find_java()
                r = tools.run([java["path"], "-version"], timeout=20)
                first = (r.stderr or r.stdout).strip().splitlines()
                java["version"] = first[0] if first else None
                java["ok"] = r.returncode == 0
            except Exception as exc:  # noqa: BLE001
                java["error"] = str(exc)
            info["java"] = java
            jar: dict[str, Any] = {"ok": False}
            try:
                jar["path"] = tools.find_tla2tools()
                jar["ok"] = True
                if java.get("ok"):
                    r = tools.run([java["path"], "-cp", jar["path"], "tlc2.TLC", "-version"], timeout=30)
                    m = re.search(r"TLC2 Version [^\n]*", r.stdout + r.stderr)
                    jar["version"] = m.group(0).strip() if m else None
            except Exception as exc:  # noqa: BLE001
                jar["error"] = str(exc)
            info["tla2tools"] = jar
            mods = {}
            for name in ("sany", "cfg", "analyze", "tlc", "render_md", "mermaid", "cli"):
                try:
                    importlib.import_module(f"tlaviz.{name}")
                    mods[name] = True
                except Exception:  # noqa: BLE001
                    mods[name] = False
            info["modules"] = mods
            info["ok"] = bool(java.get("ok") and jar.get("ok"))
            self._health = info
            return info


# ---------------------------------------------------------------------------
# API implementation (pure functions of Workspace + request data)
# ---------------------------------------------------------------------------


def _analyze(ws: Workspace, spec: Path, cfg: Path | None, *, allow_stale: bool = False) -> tuple[dict[str, Any], Any]:
    family = ("analyze", str(spec), str(cfg) if cfg else None)
    key = (*family, ws.dir_signature(spec))

    def compute() -> dict[str, Any]:
        analyze = _func("analyze", "analyze")
        t0 = time.time()
        try:
            ir = analyze(str(spec), str(cfg) if cfg else None)
        except Exception as exc:  # noqa: BLE001
            raise _tool_error(exc) from exc
        markdown = None
        markdown_error = None
        try:
            render = _func("render_md", "render_markdown")
            markdown = render(ir)
        except ApiError as exc:
            markdown_error = exc.message
        except Exception as exc:  # noqa: BLE001
            markdown_error = f"render_markdown failed: {type(exc).__name__}: {exc}"
        ir_json = to_jsonable(ir)
        try:
            mvs = _func("friendly", "model_value_sets")(ir)
        except Exception:  # noqa: BLE001
            mvs = {}
        return {
            "_spec": ir,
            "ir": ir_json,
            "model_value_sets": mvs,
            "markdown": markdown,
            "markdown_error": markdown_error,
            "diagnostics": ir_json.get("diagnostics", []) if isinstance(ir_json, dict) else [],
            "path": ws.rel(spec),
            "cfg": ws.rel(cfg) if cfg else None,
            "analyzed_at": time.time(),
            "elapsed_ms": int((time.time() - t0) * 1000),
        }

    return ws.cached(ws.analysis_cache, key, compute, family=family if allow_stale else None)


def _render_trace(result: Any) -> tuple[str | None, str | None]:
    md = mm = None
    try:
        md = _func("render_md", "render_trace_markdown")(result)
    except Exception:  # noqa: BLE001
        md = None
    try:
        mm = _func("mermaid", "trace_sequence")(result)
    except Exception:  # noqa: BLE001
        mm = None
    return md, mm


def _start_check(ws: Workspace, body: dict[str, Any]) -> Job:
    spec, cfg = ws.spec_and_cfg(body)
    run_tlc = _func("tlc", "run_tlc")
    workers = body.get("workers", 1)
    if workers in (None, "", "auto"):
        workers = os.cpu_count() or 1
    try:
        workers = max(1, min(int(workers), 256))
    except (TypeError, ValueError) as exc:
        raise ApiError(400, "'workers' must be an integer") from exc
    deadlock = body.get("deadlock")
    if deadlock is not None and not isinstance(deadlock, bool):
        raise ApiError(400, "'deadlock' must be a boolean")
    timeout = body.get("timeout")
    if timeout in ("", 0):
        timeout = None
    if timeout is not None:
        try:
            timeout = float(timeout)
        except (TypeError, ValueError) as exc:
            raise ApiError(400, "'timeout' must be a number of seconds") from exc
    params = {
        "path": ws.rel(spec),
        "cfg": ws.rel(cfg) if cfg else None,
        "workers": workers,
        "deadlock": deadlock,
        "timeout": timeout,
    }
    job = Job("check", params)

    def run() -> None:
        try:
            result = run_tlc(
                str(spec),
                str(cfg) if cfg else None,
                workers=workers,
                check_deadlock=deadlock,
                timeout=timeout,
                on_output=job.append,
                cancel_event=job.cancel_event,
            )
            job.result = result
            ws.remember_result(spec, cfg, result)
            if not job._chunks and getattr(result, "output", ""):
                job.append(result.output)
            job.markdown, job.mermaid = _render_trace(result)
            if job.cancel_event.is_set() or getattr(result, "status", None) == "cancelled":
                job.state = "cancelled"
            else:
                job.state = "done"
        except Exception as exc:  # noqa: BLE001
            job.error = f"{type(exc).__name__}: {exc}"
            job.append(f"\n[tlaviz] {job.error}\n")
            job.state = "cancelled" if job.cancel_event.is_set() else "error"
        finally:
            job.finished = time.time()

    ws.add_job(job)
    threading.Thread(target=run, name=f"tlaviz-job-{job.id}", daemon=True).start()
    return job


def _graph(ws: Workspace, body: dict[str, Any]) -> tuple[dict[str, Any], bool]:
    spec, cfg = ws.spec_and_cfg(body)
    max_states = body.get("max_states", 2000)
    try:
        max_states = max(1, min(int(max_states), 200_000))
    except (TypeError, ValueError) as exc:
        raise ApiError(400, "'max_states' must be an integer") from exc
    timeout = body.get("timeout", 120)
    key = ("graph", str(spec), str(cfg) if cfg else None, max_states, ws.dir_signature(spec))

    def compute() -> dict[str, Any]:
        fn = _func("tlc", "state_graph")
        try:
            graph = fn(str(spec), str(cfg) if cfg else None, max_states=max_states, timeout=timeout)
        except Exception as exc:  # noqa: BLE001
            raise _tool_error(exc) from exc
        data = to_jsonable(graph)
        try:
            data["mermaid"] = _func("mermaid", "state_graph")(graph)
        except Exception:  # noqa: BLE001
            data["mermaid"] = None
        data["max_states"] = max_states
        return data

    return ws.cached(ws.graph_cache, key, compute)


def _graph_rules(ws: Workspace, body: dict[str, Any]) -> tuple[dict[str, Any], bool]:
    """Per-state truth of the checked invariants (tlaviz.graph_rules) for the state-graph overlay."""
    spec, cfg = ws.spec_and_cfg(body)
    try:
        max_states = max(1, min(int(body.get("max_states", 2000)), 200_000))
    except (TypeError, ValueError) as exc:
        raise ApiError(400, "'max_states' must be an integer") from exc
    key = ("graph-rules", str(spec), str(cfg) if cfg else None, max_states, ws.dir_signature(spec))

    def compute() -> dict[str, Any]:
        fn = _func("graph_rules", "rule_truth")
        try:
            return fn(str(spec), str(cfg) if cfg else None, max_states=max_states, timeout=body.get("timeout", 120))
        except Exception as exc:  # noqa: BLE001
            raise _tool_error(exc) from exc

    return ws.cached(ws.graph_cache, key, compute)


def _canon(values: Any) -> str:
    return json.dumps(values, sort_keys=True, separators=(",", ":"))


def _explore_init(ws: Workspace, body: dict[str, Any]) -> tuple[dict[str, Any], bool]:
    spec, cfg = ws.spec_and_cfg(body)
    key = ("init", str(spec), str(cfg) if cfg else None, ws.dir_signature(spec))

    def compute() -> dict[str, Any]:
        fn = _func("tlc", "initial_states")
        try:
            nodes = fn(str(spec), str(cfg) if cfg else None)
        except Exception as exc:  # noqa: BLE001
            raise _tool_error(exc) from exc
        return {"states": [{"id": n.id, "values": n.values, "label": n.label} for n in nodes]}

    return ws.cached(ws.explore_cache, key, compute)


def _explore_next(ws: Workspace, body: dict[str, Any]) -> tuple[dict[str, Any], bool]:
    spec, cfg = ws.spec_and_cfg(body)
    state = body.get("state")
    values = state.get("values") if isinstance(state, dict) else None
    if not isinstance(values, dict) or not values:
        raise ApiError(400, "'state.values' must be a non-empty object of tagged values")
    key = ("next", str(spec), str(cfg) if cfg else None, ws.dir_signature(spec), _canon(values))

    def compute() -> dict[str, Any]:
        fn = _func("tlc", "successors")
        try:
            succ = fn(str(spec), str(cfg) if cfg else None, values)
        except Exception as exc:  # noqa: BLE001
            raise _tool_error(exc) from exc
        ir = _spec_ir(ws, spec, cfg)
        out = []
        for item in succ:
            action, node = item[0], item[1]
            args = getattr(item, "args", None)
            step, templated = _step_label(ir, action, args)
            out.append({"action": action, "values": node.values, "label": node.label, "id": node.id,
                        "args": args, "step_label": step, "label_from_template": templated})
        return {"successors": out}

    return ws.cached(ws.explore_cache, key, compute)


def _pcal(ws: Workspace, body: dict[str, Any]) -> dict[str, Any]:
    spec = ws.resolve(body.get("path"), suffixes={".tla"})
    fn = _func("tlc", "translate_pluscal")
    try:
        ok, output, diags = fn(str(spec))
    except Exception as exc:  # noqa: BLE001
        raise _tool_error(exc) from exc
    content = spec.read_text(encoding="utf-8", errors="replace")
    return {"ok": bool(ok), "output": output, "diagnostics": to_jsonable(diags), "content": content}


def _public(data: dict[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in data.items() if not k.startswith("_")}


def _spec_ir(ws: Workspace, spec: Path, cfg: Path | None) -> Any:
    data, _ = _analyze(ws, spec, cfg)
    return data["_spec"]


def _safe(errors: dict[str, str], part: str, fn: Callable[[], Any], default: Any = None) -> Any:
    """Run one independent piece of the review; record (not raise) failures so the rest still renders."""
    try:
        return fn()
    except ApiError as exc:
        errors[part] = exc.message
    except Exception as exc:  # noqa: BLE001
        errors[part] = f"{type(exc).__name__}: {exc}"
    return default


def _fallback_prose(text: str) -> dict[str, Any]:
    return {"text": f"`{text}`", "children": [], "tla": text, "loc": None, "fallback": True}


def _review_static(ws: Workspace, body: dict[str, Any], *, allow_stale: bool = False) -> tuple[dict[str, Any], Any]:
    spec, cfg = ws.spec_and_cfg(body)
    family = ("review-static", str(spec), str(cfg) if cfg else None)
    key = (*family, ws.dir_signature(spec))

    def compute() -> dict[str, Any]:
        ir = _spec_ir(ws, spec, cfg)
        errors: dict[str, str] = {}
        english = lambda name: _func("english", name)  # noqa: E731
        actions = _safe(errors, "actions", lambda: english("action_summaries")(ir), {})
        variables = _safe(errors, "variables", lambda: english("variable_summaries")(ir), {})
        scope = _safe(errors, "scope", lambda: english("model_scope")(ir), [])
        findings = _safe(errors, "findings", lambda: _func("review_static", "static_findings")(ir), [])
        explain = _safe(errors, "definitions", lambda: english("explain_definition"))
        definitions: dict[str, Any] = {}
        inv_names: list[str] = []
        if ir.model is not None:
            inv_names = list(ir.model.invariants)
        properties = list(ir.model.properties) if ir.model is not None else []
        for mod in ir.modules.values():
            for d in mod.definitions:
                if explain is not None and d.name not in definitions:
                    try:
                        definitions[d.name] = to_jsonable(explain(ir, d.name))
                    except Exception as exc:  # noqa: BLE001
                        definitions[d.name] = _fallback_prose(d.body_source or d.source)
                        errors.setdefault("definitions", f"{d.name}: {type(exc).__name__}: {exc}")
                if ("invariant" in d.roles or "type_invariant" in d.roles) and d.name not in inv_names and ir.model is None:
                    inv_names.append(d.name)
        # Rules of the whole model: every setup (cfg) of this spec, for the model review page.
        model_invs: list[str] = list(inv_names)
        model_props: list[str] = list(properties)
        try:
            cfg_paths = [str(ws.resolve(m["cfg"], suffixes={".cfg"})) for m in _spec_models(ws, spec)]
            for st in _func("setups", "compare_setups")(cfg_paths, None) if cfg_paths else []:
                model_invs += [n for n in st.invariants if n not in model_invs]
                model_props += [n for n in st.properties if n not in model_props]
        except Exception as exc:  # noqa: BLE001
            errors.setdefault("model_rules", f"{type(exc).__name__}: {exc}")
        conjuncts: dict[str, Any] = {}
        antecedents: dict[str, Any] = {}
        for name in model_invs:
            c = _safe(errors, "conjuncts", lambda n=name: english("invariant_conjuncts")(ir, n))
            if c is not None:
                conjuncts[name] = [{"tla": t, "prose": to_jsonable(p)} for t, p in c]
            a = _safe(errors, "antecedents", lambda n=name: english("implication_antecedents")(ir, n))
            if a is not None:
                antecedents[name] = a
        # Proof modules (TLAPS) that prove things about this spec: static outline only (no tlapm here).
        proofs_json: list[Any] = []
        proof_defs: dict[str, Any] = {}
        proof_conjuncts: dict[str, Any] = {}
        res = _safe(errors, "proofs", lambda: _proofs_for(ws, spec, ir))
        if res:
            reports, pspecs = res
            for r in reports:
                pj = to_jsonable(r)
                pj["rel_path"] = ws.rel(r.path) if r.path and _inside(ws, r.path) else None
                proofs_json.append(pj)
                pspec = pspecs.get(r.module)
                if pspec is None:
                    continue
                for mod in pspec.modules.values():
                    for d in mod.definitions:
                        if d.name in definitions or d.name in proof_defs or explain is None:
                            continue
                        try:
                            proof_defs[d.name] = to_jsonable(explain(pspec, d.name))
                        except Exception:  # noqa: BLE001
                            proof_defs[d.name] = _fallback_prose(d.body_source or d.source)
                for ind in r.inductive_invariants:
                    c = _safe(errors, "proof_conjuncts", lambda n=ind, ps=pspec: english("invariant_conjuncts")(ps, n))
                    if c is not None:
                        proof_conjuncts[ind] = [{"tla": t, "prose": to_jsonable(pr)} for t, pr in c]
            pf = _safe(errors, "proof_findings", lambda: _func("proofs", "proof_findings")(ir, reports, pspecs), [])
            known = {f.id for f in (findings or [])}
            findings = list(findings or []) + [f for f in pf if f.id not in known]
        definitions.update({k: v for k, v in proof_defs.items() if k not in definitions})
        refs_json: list[Any] = []
        refs = _safe(errors, "refinements", lambda: _func("refinement", "refinements")(ir, spec_dir=str(spec.parent)), [])
        for r in refs or []:
            rj = to_jsonable(r)
            amod = ir.modules.get(r.abstract_module)
            rj["abstract_doc"] = amod.doc if amod is not None else None
            rj["abstract_rel"] = ws.rel(r.abstract_path) if r.abstract_path and _inside(ws, r.abstract_path) else None
            if amod is not None:
                rj["abstract_actions"] = [d.name for d in amod.definitions if "action" in d.roles]
                rj["abstract_variables"] = [v.name for v in amod.variables]
                rj["abstract_variable_docs"] = {v.name: v.doc for v in amod.variables if v.doc}
            _describe_mapping(ir, rj)
            render = _render_func("mapping_diagram")
            if render is not None:
                try:
                    rj["mapping_mermaid"] = render(r)
                except Exception:  # noqa: BLE001
                    pass
            refs_json.append(rj)
        markdown = _safe(errors, "markdown", lambda: _func("render_review", "render_review_markdown")(ir))
        return {
            "actions": to_jsonable(actions),
            "variables": to_jsonable(variables),
            "findings": to_jsonable(findings),
            "scope": to_jsonable(scope),
            "invariants": {n: definitions.get(n) for n in model_invs},
            "invariant_names": inv_names,
            "property_names": properties,
            "model_invariant_names": model_invs,
            "model_property_names": model_props,
            "headlines": _rule_headlines(ir, list(model_invs) + list(model_props)),
            "doc_titles": _doc_titles(ir, list(model_invs) + list(model_props) + list(actions or {})),
            "conjuncts": conjuncts,
            "antecedents": antecedents,
            "definitions": definitions,
            "markdown": markdown,
            "proofs": proofs_json,
            "refinements": refs_json,
            "model_value_sets": _safe(errors, "model_value_sets", lambda: _func("friendly", "model_value_sets")(ir), {}),
            "induced": ws.is_induced(spec),
            "proof_conjuncts": proof_conjuncts,
            "errors": errors,
            "ok": ir.ok,
            "path": ws.rel(spec),
            "cfg": ws.rel(cfg) if cfg else None,
        }

    return ws.cached(ws.analysis_cache, key, compute, family=family if allow_stale else None)


def _inside(ws: Workspace, path: str) -> bool:
    try:
        Path(path).resolve().relative_to(ws.root)
        return True
    except ValueError:
        return False


def _start_proof(ws: Workspace, body: dict[str, Any]) -> Job:
    """Run tlapm on the proof modules of a spec (or one given proof module)."""
    spec, cfg = ws.spec_and_cfg(body)
    proofs_for = _func("proofs", "proofs_for")
    run_tlapm = _func("tlaps", "run_tlapm")
    only = body.get("proof")
    only_path = str(ws.resolve(only, suffixes={".tla"})) if only else None
    fresh = bool(body.get("fresh"))
    timeout = body.get("timeout", 900)
    job = Job("proof", {"path": ws.rel(spec), "cfg": ws.rel(cfg) if cfg else None, "proof": only})

    def progress(msg: str) -> None:
        msg = str(msg).rstrip("\n")
        job.progress.append(msg)
        job.append(msg + "\n")

    def run() -> None:
        try:
            ir = _spec_ir(ws, spec, cfg)
            reports, _ = proofs_for(str(spec), ir)
            if only_path:
                reports = [r for r in reports if r.path and str(Path(r.path).resolve()) == only_path]
            if not reports:
                raise ApiError(404, "no TLAPS proof module found for this spec")
            out = []
            for r in reports:
                if job.cancel_event.is_set():
                    break
                progress(f"Checking the proofs in {r.module} with TLAPS…")
                rep = run_tlapm(r.path, timeout=timeout, on_progress=progress, cancel_event=job.cancel_event, use_fingerprints=not fresh, report=r)
                if rep.tlapm_ran and not job.cancel_event.is_set():
                    with ws.results_lock:
                        ws.proof_results[str(Path(rep.path).resolve())] = {"sig": ws.dir_signature(Path(rep.path)), "report": rep, "time": time.time()}
                rj = to_jsonable(rep)
                rj["rel_path"] = ws.rel(rep.path) if rep.path and _inside(ws, rep.path) else None
                out.append(rj)
            job.result = {"proofs": out}
            job.state = "cancelled" if job.cancel_event.is_set() else "done"
        except Exception as exc:  # noqa: BLE001
            job.error = exc.message if isinstance(exc, ApiError) else _tool_error(exc).message
            progress(f"Error: {job.error}")
            job.state = "cancelled" if job.cancel_event.is_set() else "error"
        finally:
            job.finished = time.time()

    ws.add_job(job)
    threading.Thread(target=run, name=f"tlaviz-proof-{job.id}", daemon=True).start()
    return job


def _viz_func(name: str) -> Callable[..., Any]:
    """tour / lifecycle / lifecycle_candidates live in tlaviz.explore_viz (or tlaviz.review)."""
    for mod in ("explore_viz", "review"):
        try:
            fn = getattr(importlib.import_module(f"tlaviz.{mod}"), name, None)
        except ImportError:
            fn = None
        if fn is not None:
            return fn
    raise ApiError(501, f"{name} is not available yet")


def _induced(ws: Workspace, src: dict[str, Any], abstract: Any = None) -> dict[str, Any]:
    """Create (or reuse) the induced model of a refinement: the abstract spec with the constants of
    the implementation model ``src`` = {"path","cfg"}.  Written to the tlaviz cache, never the user's folder."""
    import hashlib

    impl, cfg = ws.spec_and_cfg({"path": src.get("path"), "cfg": src.get("cfg")})
    if cfg is None:
        raise ApiError(400, "the implementation needs a model (.cfg) to induce constants from")
    ir = _spec_ir(ws, impl, cfg)
    refs = _func("refinement", "refinements")(ir, spec_dir=str(impl.parent))
    if isinstance(abstract, str) and abstract and not abstract.startswith("@induced/"):
        want = Path(abstract).stem
        refs = [r for r in refs if r.abstract_module == want or (r.abstract_path and Path(r.abstract_path).name == Path(abstract).name)]
    if not refs or not refs[0].abstract_path:
        raise ApiError(404, "this model does not claim to behave like a simpler spec (no refinement found)")
    ref = refs[0]
    apath = Path(ref.abstract_path).resolve()
    sig = ws.dir_signature(impl) + ws.dir_signature(apath)
    key = hashlib.sha1(repr((str(impl), str(cfg), str(apath), sig)).encode()).hexdigest()[:12]
    with ws.induced_lock:
        out = ws.induced_root / key
        if key not in ws.induced or not out.is_dir():
            out.mkdir(parents=True, exist_ok=True)
            # sibling modules the abstract spec may EXTEND / INSTANCE
            for f in apath.parent.glob("*.tla"):
                shutil.copy(f, out / f.name)
            res = _func("refinement", "write_induced_model")(str(apath), ir, str(out))
            if res is None:
                raise ApiError(422, f"{ref.abstract_module} cannot be checked on its own with this model's constants (its constant values depend on the implementation)")
            tla, cfgp = Path(res[0]), Path(res[1])
            if not tla.is_file():
                tla = out / apath.name
            (out / "induced.json").write_text(json.dumps({"tla": tla.name, "cfg": cfgp.name}), encoding="utf-8")
            ws.induced[key] = out
        meta = json.loads((out / "induced.json").read_text(encoding="utf-8"))
    return {
        "path": f"@induced/{key}/{meta['tla']}",
        "cfg": f"@induced/{key}/{meta['cfg']}",
        "abstract_module": ref.abstract_module,
        "abstract_path": ws.rel(apath) if _inside(ws, str(apath)) else None,
        "impl": {"path": ws.rel(impl), "cfg": ws.rel(cfg)},
        "label": f"{ref.abstract_module} (as seen by {impl.stem} · {cfg.stem})",
    }


def _proofs_for(ws: Workspace, spec: Path, ir: Any) -> Any:
    """proofs.proofs_for (static outline: SANY of every proof module, no tlapm), cached per folder state."""
    fn = _func("proofs", "proofs_for")
    key = ("proofs_for", str(spec), ws.dir_signature(spec))
    value, _ = ws.cached(ws.analysis_cache, key, lambda: fn(str(spec), ir))
    return value


def _review_export(ws: Workspace, spec: Path, cfg: Path | None) -> str:
    """The reviewer's guide: the model review plus a short section per setup, from cached results."""
    render = _func("render_review", "render_review_markdown")
    ir = _spec_ir(ws, spec, cfg if cfg is not None else ws.default_cfg(spec))
    all_reports: dict[str, Any] = {}
    for m in _spec_models(ws, spec):
        c = ws.resolve(m["cfg"], suffixes={".cfg"})
        hit = ws.latest_result(spec, c)
        all_reports[os.path.relpath(c, spec.parent).replace(os.sep, "/")] = hit["result"] if hit else None
    report = None
    if cfg is not None:
        hit = ws.latest_result(spec, cfg)
        if hit and type(hit["result"]).__name__ == "ReviewReport":
            report = hit["result"]
    try:
        return render(ir, report, all_reports=all_reports, reference_link=spec.stem + ".md")
    except Exception as exc:  # noqa: BLE001
        raise ApiError(500, f"rendering the reviewer's guide failed: {type(exc).__name__}: {exc}") from exc


def _spec_models(ws: Workspace, spec: Path) -> list[dict[str, Any]]:
    """The model (cfg) entries of /api/models that belong to ``spec`` (friendly labels included)."""
    rel = ws.rel(spec)
    if rel.startswith("@induced/"):
        return []
    return [m for m in _models(ws)["models"] if m["spec"] == rel]


def _guarantees(ws: Workspace, body: dict[str, Any]) -> dict[str, Any]:
    spec = ws.resolve(body.get("path"), suffixes={".tla"})
    fn = _func("guarantees", "guarantees")
    models = _spec_models(ws, spec)
    cfgs = [ws.resolve(m["cfg"], suffixes={".cfg"}) for m in models]
    if ws.rel(spec).startswith("@induced/") and body.get("cfg"):
        cfgs = [ws.resolve(body["cfg"], suffixes={".cfg"})]
    main_cfg = ws.resolve(body["cfg"], suffixes={".cfg"}) if body.get("cfg") else (cfgs[0] if cfgs else None)
    ir = _spec_ir(ws, spec, main_cfg)
    reports: dict[str, Any] = {}
    meta: dict[str, Any] = {}
    # guarantees() keys cfgs relative to the spec's folder; the UI uses workspace-relative paths.
    to_root: dict[str, str] = {}
    for c in cfgs:
        hit = ws.latest_result(spec, c)
        local = os.path.relpath(c, spec.parent).replace(os.sep, "/")
        to_root[local] = ws.rel(c)
        reports[local] = hit["result"] if hit else None
        meta[ws.rel(c)] = {"checked_at": hit["time"] if hit else None, "kind": type(hit["result"]).__name__ if hit else None}
    proofs = None
    try:
        static_reports, _ = _proofs_for(ws, spec, ir)
        proofs = []
        for r in static_reports:
            key = str(Path(r.path).resolve()) if r.path else None
            with ws.results_lock:
                hit = ws.proof_results.get(key) if key else None
            if hit and hit["sig"] == ws.dir_signature(Path(r.path)):
                proofs.append(hit["report"])
            else:
                # Use the proof outline from the latest review of any model, if it ran tlapm.
                ran = None
                for c in cfgs:
                    h = ws.latest_result(spec, c)
                    for pr in getattr(h["result"], "proofs", []) if h else []:
                        if pr.module == r.module and pr.tlapm_ran:
                            ran = pr
                proofs.append(ran or r)
    except ApiError:
        proofs = None
    try:
        report = fn(ir, reports, proofs=proofs)
    except Exception as exc:  # noqa: BLE001
        raise _tool_error(exc) from exc
    out = to_jsonable(report)
    conv = lambda c: to_root.get(c, c)  # noqa: E731
    out["models"] = [conv(c) for c in out.get("models", [])]
    out["matrix"] = {rule: {conv(c): st for c, st in row.items()} for rule, row in out.get("matrix", {}).items()}
    for g in out.get("guarantees", []):
        for e in g.get("evidence", []):
            if e.get("kind") != "proof" and isinstance(e.get("source"), str):
                e["source"] = conv(e["source"])
    out["model_labels"] = {m["cfg"]: m["label"] for m in models}
    out["model_meta"] = meta
    gnames = [g.get("name") for g in out.get("guarantees", [])]
    heads = _rule_headlines(ir, gnames)
    titles = _doc_titles(ir, gnames)
    for g in out.get("guarantees", []):
        g["rule_headline"] = heads.get(g.get("name"))
        g["doc_title"] = titles.get(g.get("name"))
    return out


def _describe_mapping(ir: Any, rj: dict[str, Any]) -> None:
    """Per mapping entry: the definition it names (if any), its author sentence and a short verified sentence."""
    import re as _re

    try:
        headline = _func("english", "rule_headline")
        words = getattr(_module("english"), "name_words", None)
    except ApiError:
        return
    for m in rj.get("mapping") or []:
        tla = str(m.get("tla") or "").strip()
        if m.get("implicit") or not _re.fullmatch(r"[A-Za-z_]\w*", tla):
            continue
        m["def_name"] = tla
        m["doc_title"] = _doc_titles(ir, [tla]).get(tla)
        try:
            hl = headline(ir, tla)
        except Exception:  # noqa: BLE001
            hl = None
        if hl and not (words and hl == words(tla)):
            m["headline"] = hl


def _doc_titles(ir: Any, names: list[Any]) -> dict[str, Any]:
    """english.doc_title per definition: the author's first sentence, or None (e.g. a bare "(1)")."""
    try:
        fn = _func("english", "doc_title")
    except ApiError:
        return {}
    defs: dict[str, Any] = {}
    for mod in getattr(ir, "modules", {}).values():
        for d in mod.definitions:
            defs.setdefault(d.name, d)
    out: dict[str, Any] = {}
    for n in names:
        d = defs.get(n) if isinstance(n, str) else None
        if d is None or n in out:
            continue
        try:
            out[n] = fn(d)
        except Exception:  # noqa: BLE001
            out[n] = None
    return out


def _rule_headlines(ir: Any, names: list[Any]) -> dict[str, Any]:
    """english.rule_headline per rule (one plain sentence for card titles), when available."""
    try:
        fn = _func("english", "rule_headline")
    except ApiError:
        return {}
    out: dict[str, Any] = {}
    for n in names:
        if not isinstance(n, str) or n in out:
            continue
        try:
            v = fn(ir, n)
        except Exception:  # noqa: BLE001
            continue
        if v:
            out[n] = v if isinstance(v, str) else to_jsonable(v)
    return out


def _start_check_all(ws: Workspace, body: dict[str, Any]) -> Job:
    spec = ws.resolve(body.get("path"), suffixes={".tla"})
    run_tlc = _func("tlc", "run_tlc")
    models = _spec_models(ws, spec)
    if not models:
        raise ApiError(404, "this spec has no models (.cfg) to check")
    only = body.get("cfgs")
    if only is not None:
        if not isinstance(only, list) or not all(isinstance(c, str) for c in only):
            raise ApiError(400, "'cfgs' must be a list of .cfg paths")
        wanted = {ws.rel(ws.resolve(c, suffixes={".cfg"})) for c in only}
        models = [m for m in models if m["cfg"] in wanted]
        if not models:
            raise ApiError(400, "none of 'cfgs' is a setup of this spec")
    timeout = body.get("timeout", 300)
    try:
        timeout = None if timeout in (None, "", 0) else float(timeout)
    except (TypeError, ValueError) as exc:
        raise ApiError(400, "'timeout' must be a number of seconds") from exc
    workers = max(1, min(int(body.get("workers", 1) or 1), 64))
    job = Job("check_all", {"path": ws.rel(spec), "models": [m["cfg"] for m in models], "timeout": timeout})
    job.extra["completed"] = []
    job.extra["current"] = None

    def run() -> None:
        try:
            for i, m in enumerate(models):
                if job.cancel_event.is_set():
                    break
                cfg = ws.resolve(m["cfg"], suffixes={".cfg"})
                job.extra["current"] = m["cfg"]
                msg = f"Checking {m['label']} ({i + 1} of {len(models)})…"
                job.progress.append(msg)
                job.append(msg + "\n")
                t0 = time.time()
                result = run_tlc(str(spec), str(cfg), workers=workers, timeout=timeout, cancel_event=job.cancel_event)
                if job.cancel_event.is_set():
                    break
                ws.remember_result(spec, cfg, result)
                job.extra["completed"] = job.extra["completed"] + [{"cfg": m["cfg"], "status": result.status, "seconds": round(time.time() - t0, 1), "summary": result.summary}]
            job.extra["current"] = None
            job.state = "cancelled" if job.cancel_event.is_set() else "done"
        except Exception as exc:  # noqa: BLE001
            job.error = exc.message if isinstance(exc, ApiError) else _tool_error(exc).message
            job.state = "error"
        finally:
            job.finished = time.time()

    ws.add_job(job)
    threading.Thread(target=run, name=f"tlaviz-checkall-{job.id}", daemon=True).start()
    return job


def _step_label(ir: Any, action: str | None, args: Any) -> tuple[str | None, bool]:
    """Friendly one-line label of a step from its exact bindings: (label, from_author_template)."""
    if not action or args is None:
        return None, False
    try:
        fr = importlib.import_module("tlaviz.friendly")
    except ImportError:
        return None, False
    if isinstance(args, list):
        if len(args) != 1:
            return None, False  # several bindings produce this step: no single label
        args = args[0]
    base = action.split("(")[0].strip()
    template = None
    for mod in ir.modules.values():
        for d in mod.definitions:
            if d.name == base and getattr(d, "label_template", None):
                template = d.label_template
    try:
        ctx = fr.model_value_sets(ir)
        label = fr.describe_step(base, args, ctx=ctx, template=template)
    except Exception:  # noqa: BLE001
        return None, False
    templated = bool(template) and label != fr.describe_step(base, args, ctx=ctx)
    return label, templated


def _render_func(name: str) -> Callable[..., Any] | None:
    """Diagram builders may live in tlaviz.mermaid or tlaviz.render_review."""
    for mod in ("mermaid", "render_review"):
        try:
            fn = getattr(importlib.import_module(f"tlaviz.{mod}"), name, None)
        except Exception:  # noqa: BLE001
            fn = None
        if fn is not None:
            return fn
    return None


def _design(ws: Workspace, spec: Path, cfg: Path | None) -> tuple[Any, Any]:
    """(SpecIR, DesignModel) - cached per analysis."""
    key = ("design", str(spec), str(cfg) if cfg else None, ws.dir_signature(spec))

    def compute() -> Any:
        ir = _spec_ir(ws, spec, cfg)
        try:
            return (ir, _func("design", "design_model")(ir))
        except ApiError:
            raise
        except Exception as exc:  # noqa: BLE001
            raise _tool_error(exc) from exc

    value, _ = ws.cached(ws.analysis_cache, key, compute)
    return value


def _trace_extras(ws: Workspace, spec: Path, cfg: Path | None, trace: Any) -> dict[str, Any]:
    """{"events", "sequence"} for a trace (list of TraceState objects or their JSON); best effort."""
    out: dict[str, Any] = {"events": None, "sequence": None}
    if not trace:
        return out
    try:
        from .results import TraceState

        states = [t if isinstance(t, TraceState) else TraceState(**{k: v for k, v in t.items() if k in TraceState.__dataclass_fields__}) for t in trace]
        ir0 = _spec_ir(ws, spec, cfg)
        labels = [_step_label(ir0, st.action, getattr(st, "args", None)) for st in states]
        out["step_labels"] = [lb for lb, _ in labels]
        out["step_label_templated"] = [t for _, t in labels]
        ir, design = _design(ws, spec, cfg)
        events = _func("design", "trace_events")(ir, design, states)
        out["events"] = to_jsonable(events)
        seq = _render_func("sequence_diagram")
        if seq is not None:
            out["sequence"] = seq(design, events)
    except Exception as exc:  # noqa: BLE001
        out["events_error"] = f"{type(exc).__name__}: {exc}"
    return out


def _start_simple_job(ws: Workspace, kind: str, params: dict[str, Any], work: Callable[[Job], None]) -> Job:
    job = Job(kind, params)

    def run() -> None:
        try:
            work(job)
            job.state = "cancelled" if job.cancel_event.is_set() else "done"
        except Exception as exc:  # noqa: BLE001
            job.error = exc.message if isinstance(exc, ApiError) else _tool_error(exc).message
            job.state = "cancelled" if job.cancel_event.is_set() else "error"
        finally:
            job.finished = time.time()

    ws.add_job(job)
    threading.Thread(target=run, name=f"tlaviz-{kind}-{job.id}", daemon=True).start()
    return job


def _start_tour(ws: Workspace, body: dict[str, Any]) -> Job:
    spec, cfg = ws.spec_and_cfg(body)
    fn = _viz_func("tour")
    timeout = body.get("timeout", 120)
    key = ("tour", str(spec), str(cfg) if cfg else None, ws.dir_signature(spec))

    def work(job: Job) -> None:
        job.progress.append("Looking for a short run in which every step happens…")
        result, hit = ws.cached(ws.explore_cache, key, lambda: fn(str(spec), str(cfg) if cfg else None, timeout=timeout))
        job.result = result
        job.extra.update(_trace_extras(ws, spec, cfg, getattr(result, "trace", None)))
        job.extra["cached"] = hit

    return _start_simple_job(ws, "tour", {"path": ws.rel(spec), "cfg": ws.rel(cfg) if cfg else None}, work)


def _start_lifecycle(ws: Workspace, body: dict[str, Any]) -> Job:
    spec, cfg = ws.spec_and_cfg(body)
    expr = body.get("expression")
    if not isinstance(expr, str) or not expr.strip() or len(expr) > 500 or "\n" in expr:
        raise ApiError(400, "'expression' must be a short single-line TLA+ expression")
    fn = _viz_func("lifecycle")
    max_states = body.get("max_states", 200_000)
    try:
        max_states = max(1, min(int(max_states), 2_000_000))
    except (TypeError, ValueError) as exc:
        raise ApiError(400, "'max_states' must be an integer") from exc
    key = ("lifecycle", str(spec), str(cfg) if cfg else None, expr.strip(), max_states, ws.dir_signature(spec))

    def work(job: Job) -> None:
        job.progress.append(f"Following {expr.strip()} through every reachable state…")
        lc, hit = ws.cached(ws.explore_cache, key, lambda: fn(str(spec), str(cfg) if cfg else None, expr.strip(), max_states=max_states, timeout=body.get("timeout", 120)))
        job.result = lc
        render = _render_func("lifecycle_diagram")
        if render is not None:
            try:
                job.extra["mermaid"] = render(lc)
            except Exception as exc:  # noqa: BLE001
                job.extra["mermaid_error"] = str(exc)
        job.extra["cached"] = hit

    return _start_simple_job(ws, "lifecycle", {"path": ws.rel(spec), "cfg": ws.rel(cfg) if cfg else None, "expression": expr.strip()}, work)


def _lifecycle_candidates(ws: Workspace, body: dict[str, Any]) -> tuple[Any, bool]:
    spec, cfg = ws.spec_and_cfg(body)
    fn = _viz_func("lifecycle_candidates")
    key = ("lc-candidates", str(spec), str(cfg) if cfg else None, ws.dir_signature(spec))

    def compute() -> Any:
        try:
            return {"candidates": list(fn(str(spec), str(cfg) if cfg else None, max_states=20_000, timeout=30)), "too_big": False}
        except Exception as exc:  # noqa: BLE001
            # Suggestions are optional: on big / slow models say so instead of failing.
            return {"candidates": [], "too_big": True, "message": f"Too big to compute suggestions quickly ({type(exc).__name__}). Type an expression instead."}

    return ws.cached(ws.explore_cache, key, compute)


def _narrate(ir: Any, result: Any) -> Any:
    if result is None or not getattr(result, "trace", None):
        return None
    try:
        return to_jsonable(_func("render_review", "narrate_trace")(ir, result))
    except Exception:  # noqa: BLE001
        return None


def _start_review(ws: Workspace, body: dict[str, Any]) -> Job:
    spec, cfg = ws.spec_and_cfg(body)
    run_review = _func("review", "run_review")
    timeout = body.get("timeout", 600)
    try:
        timeout = None if timeout in (None, "", 0) else float(timeout)
    except (TypeError, ValueError) as exc:
        raise ApiError(400, "'timeout' must be a number of seconds") from exc
    job = Job("review", {"path": ws.rel(spec), "cfg": ws.rel(cfg) if cfg else None, "timeout": timeout})

    def progress(msg: str) -> None:
        msg = str(msg).rstrip("\n")
        job.progress.append(msg)
        job.append(msg + "\n")

    def run() -> None:
        try:
            ir = _spec_ir(ws, spec, cfg)
            report = run_review(str(spec), str(cfg) if cfg else None, timeout=timeout, on_progress=progress, cancel_event=job.cancel_event)
            job.result = report
            if not job.cancel_event.is_set():
                ws.remember_result(spec, cfg, report)
            tlc = getattr(report, "tlc", None)
            if tlc is not None and getattr(tlc, "output", ""):
                job.extra["tlc_output_length"] = len(tlc.output)
            job.extra["story"] = _narrate(ir, tlc)
            job.extra.update(_trace_extras(ws, spec, cfg, getattr(tlc, "trace", None)))
            try:
                job.markdown = _func("render_review", "render_review_markdown")(ir, report)
            except Exception as exc:  # noqa: BLE001
                job.extra["markdown_error"] = str(exc)
            job.state = "cancelled" if job.cancel_event.is_set() else "done"
        except Exception as exc:  # noqa: BLE001
            job.error = _tool_error(exc).message if not isinstance(exc, ApiError) else exc.message
            progress(f"Error: {job.error}")
            job.state = "cancelled" if job.cancel_event.is_set() else "error"
        finally:
            job.finished = time.time()

    ws.add_job(job)
    threading.Thread(target=run, name=f"tlaviz-review-{job.id}", daemon=True).start()
    return job


def _start_witness(ws: Workspace, body: dict[str, Any]) -> Job:
    spec, cfg = ws.spec_and_cfg(body)
    action = body.get("action")
    if not isinstance(action, str) or not action.strip():
        raise ApiError(400, "'action' must be a non-empty string")
    fn = _func("review", "witness")
    timeout = body.get("timeout", 300)
    job = Job("witness", {"path": ws.rel(spec), "cfg": ws.rel(cfg) if cfg else None, "action": action})
    key = ("witness", str(spec), str(cfg) if cfg else None, action, ws.dir_signature(spec))

    def run() -> None:
        try:
            ir = _spec_ir(ws, spec, cfg)
            job.progress.append(f"Searching for the shortest way to reach a '{action}' step…")

            def compute() -> Any:
                return fn(str(spec), str(cfg) if cfg else None, action, timeout=timeout)

            result, hit = ws.cached(ws.explore_cache, key, compute)
            job.result = result
            job.extra["story"] = _narrate(ir, result)
            job.extra.update(_trace_extras(ws, spec, cfg, getattr(result, "trace", None)))
            job.extra["cached"] = hit
            job.state = "done"
        except Exception as exc:  # noqa: BLE001
            job.error = exc.message if isinstance(exc, ApiError) else _tool_error(exc).message
            job.state = "error"
        finally:
            job.finished = time.time()

    ws.add_job(job)
    threading.Thread(target=run, name=f"tlaviz-witness-{job.id}", daemon=True).start()
    return job


def _explain(ws: Workspace, body: dict[str, Any]) -> tuple[Any, bool]:
    spec, cfg = ws.spec_and_cfg(body)
    invariant = body.get("invariant")
    values = body.get("values")
    if not isinstance(invariant, str) or not invariant:
        raise ApiError(400, "'invariant' must be a non-empty string")
    if not isinstance(values, dict) or not values:
        raise ApiError(400, "'values' must be a non-empty object of tagged values")
    fn = _func("review", "explain_violation")
    key = ("explain", str(spec), str(cfg) if cfg else None, invariant, ws.dir_signature(spec), _canon(values))

    def compute() -> Any:
        try:
            return to_jsonable(fn(str(spec), str(cfg) if cfg else None, invariant, values))
        except Exception as exc:  # noqa: BLE001
            raise _tool_error(exc) from exc

    return ws.cached(ws.explore_cache, key, compute)




def _cfg_names(text: str) -> tuple[set[str], set[str], str]:
    """(referenced definition names, assigned constant names, first comment line) of a .cfg file."""
    try:
        model = _func("cfg", "parse_cfg")(text)
        refs = {x for x in [model.init, model.next, model.specification, model.symmetry, model.view, model.alias, model.postcondition] if x}
        refs |= set(model.invariants) | set(model.properties) | set(model.constraints) | set(model.action_constraints)
        refs |= set(model.overrides.values())
        consts = set(model.constants) | set(model.overrides)
    except Exception:  # noqa: BLE001
        refs, consts = set(), set()
    desc = ""
    for line in text.splitlines():
        st = line.strip()
        if st.startswith("\\*"):
            desc = st[2:].strip()
            break
        if st:
            break
    return refs, consts, desc


_DEF_RE = re.compile(r"^[ \t]*(?:LOCAL[ \t]+)?([A-Za-z_][A-Za-z0-9_]*)[ \t]*(?:\([^)]*\)|\[[^\]]*\])?[ \t]*==", re.M)
_CONST_RE = re.compile(r"^[ \t]*CONSTANTS?\b(.*?)(?=^[ \t]*(?:VARIABLES?|CONSTANTS?|ASSUME|[A-Za-z_]\w*[ \t]*(?:\(|\[|==)|-{4,}|={4,}))", re.M | re.S)
_EXT_RE = re.compile(r"^[ \t]*EXTENDS\b([^\n]*)", re.M)


def _module_names(path: Path, seen: set[Path] | None = None) -> tuple[set[str], set[str]]:
    """Definition and constant names declared in a module and the modules it EXTENDS from the same folder (text scan, for grouping only)."""
    seen = seen or set()
    if path in seen or not path.is_file():
        return set(), set()
    seen.add(path)
    text = path.read_text(encoding="utf-8", errors="replace")
    defs = set(_DEF_RE.findall(text))
    consts: set[str] = set()
    for block in _CONST_RE.findall(text):
        consts |= set(re.findall(r"([A-Za-z_]\w*)(?:\s*\([^)]*\))?", re.sub(r"\\\*[^\n]*", "", block)))
    for ext in _EXT_RE.findall(text):
        for name in re.findall(r"[A-Za-z_]\w*", ext):
            d, c = _module_names(path.with_name(name + ".tla"), seen)
            defs |= d
            consts |= c
    return defs, consts


_GENERIC_WORDS = {"Model", "Models", "Spec", "MC", "Main", "Impl", "Proof"}


def _words(stem: str) -> list[str]:
    return re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z0-9]+", stem)


def _name_match(spec_stem: str, cfg_stem: str) -> tuple[int, int]:
    """Sort key (smaller = better) for how well a spec's file name matches a cfg's name:
    more leading CamelCase words shared, then fewer leftover spec words that are not generic
    ("Model", "Spec", ...).  E.g. ShardReconfigurationJoinLeaveLiveness matches
    ShardReconfigurationModel (2 shared, nothing specific left) better than
    ShardReconfigurationEarlySwitchModel (2 shared, but "Early Switch" does not match)."""
    sw, cw = _words(spec_stem), _words(cfg_stem)
    shared = 0
    while shared < min(len(sw), len(cw)) and sw[shared] == cw[shared]:
        shared += 1
    leftover = [w for w in sw[shared:] if w not in _GENERIC_WORDS]
    return (-shared, len(leftover))


def _setup_summary(st: Any, union_inv: list[str], union_prop: list[str]) -> dict[str, Any]:
    """Compact, scannable facts about one setup for the sidebar."""
    sizes = [f"{c.name} {_short_value(c)}" for c in st.constants if c.differs and not c.value.startswith("<-")]
    note = st.note or ""
    return {
        "sizes": " · ".join(sizes),
        "rules": [len(st.invariants), len(union_inv)],
        "properties": len(st.properties),
        "deadlock_checked": st.deadlock_checked,
        "behavior": st.behavior,
        "fairness": st.fairness,
        "note": note,
        "author_says_expected_to_fail": bool(re.search(r"expected to fail|should fail|must fail", note, re.I)),
        "differences": list(st.differences),
    }


def _short_value(c: Any) -> str:
    if c.count is not None:
        inner = c.value.strip()[1:-1].strip() if c.value.strip().startswith("{") else c.value
        return inner if inner else "none"
    return c.phrase


def _attach_setup_summaries(ws: Workspace, models: list[dict[str, Any]]) -> None:
    try:
        compare = _func("setups", "compare_setups")
    except ApiError:
        return
    by_spec: dict[Any, list[dict[str, Any]]] = {}
    for m in models:
        by_spec.setdefault(m["spec"], []).append(m)
    for ms in by_spec.values():
        try:
            setups = compare([str(ws.root / m["cfg"]) for m in ms], None)
        except Exception:  # noqa: BLE001
            continue
        union_inv = sorted({i for st in setups for i in st.invariants})
        union_prop = sorted({p for st in setups for p in st.properties})
        for m, st in zip(ms, setups):
            m["setup"] = _setup_summary(st, union_inv, union_prop)


def _setups(ws: Workspace, body: dict[str, Any]) -> dict[str, Any]:
    spec = ws.resolve(body.get("path"), suffixes={".tla"})
    compare = _func("setups", "compare_setups")
    models = _spec_models(ws, spec)
    cfgs = [ws.resolve(m["cfg"], suffixes={".cfg"}) for m in models]
    ir = None
    if cfgs:
        try:
            ir = _spec_ir(ws, spec, cfgs[0])
        except ApiError:
            ir = None
    try:
        setups = compare([str(c) for c in cfgs], ir)
    except Exception as exc:  # noqa: BLE001
        raise _tool_error(exc) from exc
    out = []
    for m, c, st in zip(models, cfgs, setups):
        sj = to_jsonable(st)
        sj["cfg"] = m["cfg"]
        sj["label"] = m["label"]
        hit = ws.latest_result(spec, c)
        res = None
        if hit:
            tlc = getattr(hit["result"], "tlc", hit["result"])
            status = getattr(tlc, "status", None)
            stats = getattr(tlc, "stats", None)
            res = {
                "status": status,
                "verdict": "ok" if status == "ok" else "broken" if status in ("invariant_violated", "property_violated", "deadlock", "assumption_failed") else "partial",
                "summary": getattr(tlc, "summary", ""),
                "states": getattr(stats, "distinct", None) if stats else None,
                "time": hit["time"],
            }
        sj["last_result"] = res
        out.append(sj)
    return {"setups": out}


def _split_words(name: str) -> str:
    """CamelCase file-name part -> words, keeping acronyms and digit runs together ("2PCMultiGet" -> "2PC Multi Get")."""
    s = re.sub(r"(?<=[a-z])(?=[A-Z0-9])", " ", name)  # fooBar, foo2
    s = re.sub(r"(?<=[A-Z0-9])(?=[A-Z][a-z])", " ", s)  # PCMove -> PC Move, 2Move -> 2 Move
    return s.replace("_", " ").strip()


def _setup_label(spec_stem: str, cfg_stem: str) -> str:
    """A setup's label: what its file name adds to the model's name, or its whole name when it does not
    start with the model's name (e.g. ShardTransactions2PC.cfg as a setup of ShardReconfigurationModel)."""
    if cfg_stem == spec_stem:
        return "Default setup"
    base = spec_stem
    for suffix in ("Model", "Spec"):  # ShardReconfigurationModel -> setups named ShardReconfigurationX
        if base.endswith(suffix) and not cfg_stem.startswith(base):
            base = base[: -len(suffix)]
    if base and cfg_stem.startswith(base) and len(cfg_stem) > len(base):
        return _split_words(cfg_stem[len(base):])
    return _split_words(cfg_stem)


def _models(ws: Workspace) -> dict[str, Any]:
    """Group .cfg files with the spec they belong to ("models to review")."""
    files = ws.list_files()
    by_dir: dict[str, dict[str, list[str]]] = {}
    for f in files:
        d = os.path.dirname(f["path"])
        by_dir.setdefault(d, {"tla": [], "cfg": []})
        if f["kind"] in ("tla", "cfg"):
            by_dir[d][f["kind"]].append(f["path"])
    models: list[dict[str, Any]] = []
    proofs: list[dict[str, Any]] = []
    unmatched_specs: list[str] = []
    for d, group in sorted(by_dir.items()):
        names = {t: _module_names(ws.root / t) for t in group["tla"]}
        used: set[str] = set()
        for c in sorted(group["cfg"]):
            text = (ws.root / c).read_text(encoding="utf-8", errors="replace")
            refs, consts, desc = _cfg_names(text)
            cstem = Path(c).stem
            same = [t for t in group["tla"] if Path(t).stem == cstem]
            if same:
                owner, how = same[0], "same name"
            else:
                fits = [t for t in group["tla"] if refs <= names[t][0] and consts <= (names[t][1] | names[t][0])]
                # Each cfg belongs to exactly one spec: among the specs that define every name it
                # uses, the one whose file name matches the cfg name best (see _name_match), then
                # alphabetical.
                fits.sort(key=lambda t: (*_name_match(Path(t).stem, cstem), t))
                owner, how = (fits[0], "defines every name the model uses") if fits else (None, "no matching spec found")
            label = _setup_label(Path(owner).stem if owner else "", cstem)
            models.append({"spec": owner, "cfg": c, "label": label or "Default setup", "description": desc, "match": how})
            if owner:
                used.add(owner)
        # Labels must be unique within one spec: fall back to the cfg file name when they collide.
        by_spec: dict[Any, list[dict[str, Any]]] = {}
        for m in models:
            if m["cfg"].startswith(d + "/" if d else ""):
                by_spec.setdefault(m["spec"], []).append(m)
        for ms in by_spec.values():
            seen: dict[str, int] = {}
            for m in ms:
                seen[m["label"]] = seen.get(m["label"], 0) + 1
            for m in ms:
                if seen[m["label"]] > 1:
                    m["label"] = Path(m["cfg"]).stem
        proof_of: dict[str, str] = {}
        try:
            find = _func("proofs", "find_proof_modules")
        except ApiError:
            find = None
        if find is not None:
            for t in sorted(used) or group["tla"]:
                try:
                    found = find(str(ws.root / t))
                except Exception:  # noqa: BLE001
                    continue
                for pth in found:
                    if not _inside(ws, pth):
                        continue
                    rel = ws.rel(pth)
                    if rel != t and rel not in used and rel not in proof_of:
                        proof_of[rel] = t
        for rel, owner in sorted(proof_of.items()):
            proofs.append({"spec": owner, "proof": rel, "label": f"Proof: {Path(rel).stem}"})
        for t in group["tla"]:
            if t not in used and t not in proof_of:
                unmatched_specs.append(t)
    _attach_setup_summaries(ws, models)
    return {"models": models, "proofs": proofs, "specs_without_model": unmatched_specs}


# ---------------------------------------------------------------------------
# HTTP layer
# ---------------------------------------------------------------------------


# ---------------------------------------------------------------------------
# Review marks ("reviewed" check-offs, stored outside the user's folder) and
# comment threads (<spec dir>/.tlaviz/comments.json, written only on explicit user action).

MARK_KINDS = ("rule", "step", "variable", "setup", "proof")


def _notes_spec(ws: Workspace, path: Any) -> Path:
    if isinstance(path, str) and path.startswith("@induced/"):
        raise ApiError(403, "generated models cannot be marked or commented")
    return ws.resolve(path, suffixes={".tla"})


def _notes_ir(ws: Workspace, spec: Path, cfg: Any = None, *, allow_stale: bool = True) -> Any:
    """IR for marks/comments; reads may use the previous analysis while a fresh one is computed
    (the page polls, so stale/changed states catch up within seconds)."""
    cfg_path = ws.resolve(cfg, suffixes={".cfg"}) if cfg else ws.default_cfg(spec)
    if not allow_stale:
        return _spec_ir(ws, spec, cfg_path)
    data, hit = _analyze(ws, spec, cfg_path, allow_stale=True)
    if hit == "stale":
        ws.stale_reads.add(str(spec))
    else:
        ws.stale_reads.discard(str(spec))
    return data["_spec"]


def _setup_local(ws: Workspace, spec: Path, name: Any) -> str:
    """Root-relative cfg path from the UI -> path relative to the spec's folder (what marks/comments store)."""
    cfg = ws.resolve(name, suffixes={".cfg"})
    return os.path.relpath(cfg, spec.parent).replace(os.sep, "/")


def _setup_rel(ws: Workspace, spec: Path, name: Any) -> Any:
    """Spec-folder-relative cfg name -> root-relative path for the UI."""
    try:
        p = (spec.parent / str(name)).resolve()
        return ws.rel(p) if _inside(ws, p) else name
    except Exception:  # noqa: BLE001
        return name


def _marks_get(ws: Workspace, query: dict[str, str]) -> dict[str, Any]:
    spec = _notes_spec(ws, query.get("path"))
    status = _func("marks", "mark_status")(str(spec), _notes_ir(ws, spec, query.get("cfg")))
    out: dict[str, Any] = {}
    for key, m in status.items():
        if m.get("kind") == "setup":
            m = {**m, "name": _setup_rel(ws, spec, m.get("name"))}
            key = f"setup:{m['name']}"
        out[key] = m
    return {"path": ws.rel(spec), "marks": out, "analysis_stale": str(spec) in ws.stale_reads}


def _marks_put(ws: Workspace, body: dict[str, Any]) -> dict[str, Any]:
    spec = _notes_spec(ws, body.get("path"))
    kind, name = body.get("kind"), body.get("name")
    if kind not in MARK_KINDS or not isinstance(name, str) or not name:
        raise ApiError(400, f"'kind' must be one of {', '.join(MARK_KINDS)} and 'name' a non-empty string")
    note = body.get("note")
    if note is not None and not isinstance(note, str):
        raise ApiError(400, "'note' must be a string")
    if kind == "setup":
        name = _setup_local(ws, spec, name)
    try:
        _func("marks", "set_mark")(str(spec), _notes_ir(ws, spec, body.get("cfg"), allow_stale=False), kind, name,
                                   reviewed=bool(body.get("reviewed", True)), note=(note or "").strip()[:500] or None)
    except KeyError as exc:
        raise ApiError(404, str(exc).strip("'\"")) from exc
    except ValueError as exc:
        raise ApiError(400, str(exc)) from exc
    return _marks_get(ws, {"path": ws.rel(spec), "cfg": body.get("cfg") or ""})


def _thread_out(ws: Workspace, spec: Path, t: dict[str, Any]) -> dict[str, Any]:
    a = dict(t.get("anchor") or {})
    if a.get("kind") == "setup":
        a["name"] = _setup_rel(ws, spec, a.get("name"))
    a.pop("sources", None)
    a.pop("fingerprint", None)
    return {**t, "anchor": a}


def _comments_get(ws: Workspace, query: dict[str, str]) -> dict[str, Any]:
    spec = _notes_spec(ws, query.get("path"))
    try:
        ir = _notes_ir(ws, spec, query.get("cfg"))
    except ApiError:
        ir = None
    threads = _func("comments", "threads_with_state")(str(spec), ir)
    out = [_thread_out(ws, spec, t) for t in threads]
    counts = {s: sum(1 for t in out if t.get("status") == s) for s in ("open", "answered", "resolved")}
    return {"path": ws.rel(spec), "threads": out, "counts": counts, "analysis_stale": str(spec) in ws.stale_reads}


def _comments_add(ws: Workspace, body: dict[str, Any]) -> dict[str, Any]:
    spec = _notes_spec(ws, body.get("path"))
    anchor = body.get("anchor")
    text = body.get("text")
    if not isinstance(anchor, dict) or not isinstance(text, str) or not text.strip():
        raise ApiError(400, "'anchor' (object) and a non-empty 'text' are required")
    kind = anchor.get("kind")
    if kind == "lines":
        try:
            start, end = int(anchor.get("start")), int(anchor.get("end"))
        except (TypeError, ValueError) as exc:
            raise ApiError(400, "line anchors need integer 'start' and 'end'") from exc
        f = ws.resolve(anchor.get("file") or ws.rel(spec), suffixes={".tla", ".cfg"})
        if f.parent != spec.parent:
            raise ApiError(400, "line comments must be on a file in the spec's folder")
        anchor = {"kind": "lines", "file": f.name, "start": start, "end": end}
    elif kind == "spec":
        anchor = {"kind": "spec"}
    elif kind in MARK_KINDS:
        name = anchor.get("name")
        if not isinstance(name, str) or not name:
            raise ApiError(400, "anchor 'name' is required")
        anchor = {"kind": kind, "name": _setup_local(ws, spec, name) if kind == "setup" else name}
    else:
        raise ApiError(400, f"unknown anchor kind: {kind}")
    setup = body.get("setup")
    try:
        ir = _notes_ir(ws, spec, body.get("cfg"), allow_stale=False)
    except ApiError:
        ir = None
    try:
        t = _func("comments", "add_thread")(str(spec), ir, anchor, text[:5000],
                                            setup=Path(str(setup)).name if setup else None)
    except KeyError as exc:
        raise ApiError(404, str(exc).strip("'\"")) from exc
    except ValueError as exc:
        raise ApiError(400, str(exc)) from exc
    return {"thread": _thread_out(ws, spec, t)}


def _comments_update(ws: Workspace, thread_id: str, action: str, body: dict[str, Any]) -> dict[str, Any]:
    spec = _notes_spec(ws, body.get("path"))
    try:
        if action == "reply":
            text = body.get("text")
            if not isinstance(text, str) or not text.strip():
                raise ApiError(400, "'text' is required")
            t = _func("comments", "reply")(str(spec), thread_id, text[:5000], author="reviewer")
        else:
            t = _func("comments", "set_status")(str(spec), thread_id, body.get("status"))
    except KeyError as exc:
        raise ApiError(404, str(exc).strip("'\"")) from exc
    except ValueError as exc:
        raise ApiError(400, str(exc)) from exc
    return {"thread": _thread_out(ws, spec, t)}


class Handler(BaseHTTPRequestHandler):
    server_version = f"tlaviz/{__version__}"
    protocol_version = "HTTP/1.1"
    workspace: Workspace  # set by make_server via subclassing
    allowed_hosts: set[str] | None
    quiet = True

    # -- plumbing ----------------------------------------------------------------

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        if not self.quiet:
            super().log_message(format, *args)

    def _common_headers(self) -> None:
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")

    def send_json(self, status: int, data: Any, headers: dict[str, str] | None = None) -> None:
        payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Cache-Control", "no-store")
        self._common_headers()
        for k, v in (headers or {}).items():
            self.send_header(k, v)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(payload)

    def send_error_json(self, status: int, message: str, **extra: Any) -> None:
        self.close_connection = True  # the request body may not have been consumed
        self.send_json(status, {"error": message, "status": status, **extra})

    def read_json(self) -> dict[str, Any]:
        length = self.headers.get("Content-Length")
        if length is None:
            if self.headers.get("Transfer-Encoding"):
                raise ApiError(411, "Content-Length required")
            return {}
        try:
            n = int(length)
        except ValueError as exc:
            raise ApiError(400, "bad Content-Length") from exc
        if n < 0 or n > MAX_BODY:
            raise ApiError(413, "request body too large")
        raw = self.rfile.read(n) if n else b""
        if not raw.strip():
            return {}
        try:
            data = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ApiError(400, f"invalid JSON body: {exc}") from exc
        if not isinstance(data, dict):
            raise ApiError(400, "JSON body must be an object")
        return data

    def check_host(self) -> None:
        if self.allowed_hosts is None:
            return
        host = self.headers.get("Host", "")
        hostname = urlsplit(f"//{host}").hostname if host else None
        if not hostname or hostname.lower() not in self.allowed_hosts:
            raise ApiError(403, f"forbidden Host header: {host!r} (DNS rebinding protection)")

    def check_mutation(self) -> None:
        ctype = (self.headers.get("Content-Type") or "").split(";")[0].strip().lower()
        if ctype != "application/json":
            raise ApiError(415, "mutating requests must have Content-Type: application/json")
        site = self.headers.get("Sec-Fetch-Site")
        if site and site.lower() not in ("same-origin", "none"):
            raise ApiError(403, f"cross-site request rejected (Sec-Fetch-Site: {site})")
        origin = self.headers.get("Origin")
        if origin is not None:
            host = self.headers.get("Host", "")
            parts = urlsplit(origin)
            if origin == "null" or parts.scheme not in ("http", "https") or parts.netloc.lower() != host.lower():
                raise ApiError(403, f"cross-origin request rejected (Origin: {origin})")

    def dispatch(self, method: str) -> None:
        try:
            self.check_host()
            url = urlsplit(self.path)
            path = url.path
            query = {k: v[-1] for k, v in parse_qs(url.query).items()}
            if path.startswith("/api/"):
                if method in ("POST", "PUT", "DELETE", "PATCH"):
                    self.check_mutation()
                self.route_api(method, path, query)
            elif method in ("GET", "HEAD"):
                self.serve_static(path)
            else:
                raise ApiError(405, "method not allowed")
        except ApiError as exc:
            self.send_error_json(exc.status, exc.message, **exc.extra)
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as exc:  # noqa: BLE001
            try:
                self.send_error_json(500, f"{type(exc).__name__}: {exc}", traceback=traceback.format_exc(limit=8))
            except Exception:  # noqa: BLE001
                pass

    def do_GET(self) -> None:  # noqa: N802
        self.dispatch("GET")

    def do_HEAD(self) -> None:  # noqa: N802
        self.dispatch("HEAD")

    def do_POST(self) -> None:  # noqa: N802
        self.dispatch("POST")

    def do_PUT(self) -> None:  # noqa: N802
        self.dispatch("PUT")

    def do_DELETE(self) -> None:  # noqa: N802
        self.dispatch("DELETE")

    def do_OPTIONS(self) -> None:  # noqa: N802
        # No CORS support on purpose: cross-origin preflights are refused.
        self.send_error_json(403, "CORS is not supported")

    # -- static ----------------------------------------------------------------

    def serve_static(self, path: str) -> None:
        if path in ("", "/", "/index.html"):
            rel = "index.html"
        elif path.startswith("/static/"):
            rel = path[len("/static/") :]
        elif path == "/favicon.ico":
            rel = "favicon.svg"
        else:
            raise ApiError(404, "not found")
        from urllib.parse import unquote

        rel = unquote(rel)
        if ".." in rel.split("/") or rel.startswith("/") or "\x00" in rel:
            raise ApiError(403, "forbidden")
        target = (STATIC_DIR / rel).resolve()
        if STATIC_DIR not in target.parents or not target.is_file():
            raise ApiError(404, "not found")
        data = target.read_bytes()
        ctype = MIME_OVERRIDES.get(target.suffix.lower()) or mimetypes.guess_type(target.name)[0] or "application/octet-stream"
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        vendor = "/vendor/" in target.as_posix()
        self.send_header("Cache-Control", "public, max-age=86400" if vendor else "no-cache")
        self._common_headers()
        if target.suffix == ".html":
            self.send_header("Content-Security-Policy", CSP)
            self.send_header("X-Frame-Options", "DENY")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(data)

    # -- API routes --------------------------------------------------------------

    def route_api(self, method: str, path: str, query: dict[str, str]) -> None:
        ws = self.workspace
        if path == "/api/health" and method in ("GET", "HEAD"):
            self.send_json(200, ws.health(refresh=query.get("refresh") == "1"))
            return
        if path == "/api/files" and method in ("GET", "HEAD"):
            self.send_json(200, {"root": ws.root.name or str(ws.root), "root_path": str(ws.root), "files": ws.list_files()})
            return
        if path == "/api/changes" and method in ("GET", "HEAD"):
            spec = ws.resolve(query.get("path"), suffixes={".tla"})
            token = ws.changes_token(spec)
            self.send_json(200, {"token": token, "changed": bool(query.get("since")) and query.get("since") != token})
            return
        if path == "/api/marks":
            if method in ("GET", "HEAD"):
                self.send_json(200, _marks_get(ws, query))
                return
            if method == "PUT":
                self.send_json(200, _marks_put(ws, self.read_json()))
                return
        if path == "/api/comments":
            if method in ("GET", "HEAD"):
                self.send_json(200, _comments_get(ws, query))
                return
            if method == "POST":
                self.send_json(200, _comments_add(ws, self.read_json()))
                return
        if path == "/api/comments/agent-instructions" and method in ("GET", "HEAD"):
            self.send_json(200, {"text": getattr(_module("comments"), "AGENT_INSTRUCTIONS", "")})
            return
        m_c = re.fullmatch(r"/api/comments/([A-Za-z0-9_-]{1,32})/(reply|status)", path)
        if m_c and method == "POST":
            self.send_json(200, _comments_update(ws, m_c.group(1), m_c.group(2), self.read_json()))
            return
        if path == "/api/file":
            if method in ("GET", "HEAD"):
                target = ws.resolve(query.get("path"))
                if target.suffix.lower() not in LISTED_KINDS:
                    raise ApiError(403, "only .tla/.cfg/.md files can be read")
                st = target.stat()
                self.send_json(
                    200,
                    {
                        "path": ws.rel(target),
                        "content": target.read_text(encoding="utf-8", errors="replace"),
                        "mtime": st.st_mtime,
                    },
                )
                return
            if method == "PUT":
                body = self.read_json()
                if str(body.get("path", "")).startswith("@induced/"):
                    raise ApiError(403, "generated models are read-only")
                target = ws.resolve(body.get("path"), must_exist=False, suffixes=WRITABLE_SUFFIXES)
                content = body.get("content")
                if not isinstance(content, str):
                    raise ApiError(400, "'content' must be a string")
                if not target.parent.is_dir():
                    raise ApiError(404, "parent directory does not exist")
                if target.exists() and not target.is_file():
                    raise ApiError(403, "not a regular file")
                expected = body.get("expected_mtime")
                if expected is not None and target.exists() and abs(target.stat().st_mtime - float(expected)) > 1e-6:
                    raise ApiError(409, "file changed on disk since it was loaded", mtime=target.stat().st_mtime)
                tmp = target.with_name(f".{target.name}.tlaviz-{uuid.uuid4().hex[:8]}.tmp")
                tmp.write_text(content, encoding="utf-8", newline="")
                os.replace(tmp, target)
                self.send_json(200, {"ok": True, "path": ws.rel(target), "mtime": target.stat().st_mtime})
                return
        if path == "/api/analyze" and method == "POST":
            body = self.read_json()
            spec, cfg = ws.spec_and_cfg(body)
            data, hit = _analyze(ws, spec, cfg, allow_stale=not body.get("fresh"))
            self.send_json(200, {**_public(data), "cached": hit is not False, "stale": hit == "stale", "token": ws.changes_token(spec)})
            return
        if path == "/api/check" and method == "POST":
            job = _start_check(ws, self.read_json())
            self.send_json(200, {"job": job.id})
            return
        if path == "/api/jobs" and method == "GET":
            with ws.jobs_lock:
                jobs = list(ws.jobs.values())
            self.send_json(
                200,
                {"jobs": [{"id": j.id, "kind": j.kind, "state": j.state, "params": j.params, "created": j.created} for j in jobs]},
            )
            return
        m = re.fullmatch(r"/api/jobs/([0-9a-f]+)(/cancel)?", path)
        if m:
            job = ws.get_job(m.group(1))
            if m.group(2) and method == "POST":
                self.read_json()
                job.cancel_event.set()
                self.send_json(200, {"ok": True})
                return
            if not m.group(2) and method == "GET":
                try:
                    since = max(0, int(query.get("since", "0")))
                except ValueError:
                    since = 0
                self.send_json(200, job.to_json(since))
                return
        if path == "/api/graph/rules" and method == "POST":
            data, hit = _graph_rules(ws, self.read_json())
            self.send_json(200, {**data, "cached": hit})
            return
        if path == "/api/graph" and method == "POST":
            data, hit = _graph(ws, self.read_json())
            self.send_json(200, {**data, "cached": hit})
            return
        if path == "/api/explore/init" and method == "POST":
            data, hit = _explore_init(ws, self.read_json())
            self.send_json(200, {**data, "cached": hit})
            return
        if path == "/api/explore/next" and method == "POST":
            data, hit = _explore_next(ws, self.read_json())
            self.send_json(200, {**data, "cached": hit})
            return
        if path == "/api/models" and method == "GET":
            self.send_json(200, _models(ws))
            return
        if path == "/api/review/static" and method == "POST":
            body = self.read_json()
            data, hit = _review_static(ws, body, allow_stale=True)
            spec, _ = ws.spec_and_cfg(body)
            self.send_json(200, {**data, "cached": hit is not False, "stale": hit == "stale", "token": ws.changes_token(spec)})
            return
        if path == "/api/review/run" and method == "POST":
            job = _start_review(ws, self.read_json())
            self.send_json(200, {"job": job.id})
            return
        if path == "/api/witness" and method == "POST":
            job = _start_witness(ws, self.read_json())
            self.send_json(200, {"job": job.id})
            return
        if path == "/api/setups" and method == "POST":
            self.send_json(200, _setups(ws, self.read_json()))
            return
        if path == "/api/guarantees" and method == "POST":
            self.send_json(200, _guarantees(ws, self.read_json()))
            return
        if path == "/api/check-all" and method == "POST":
            job = _start_check_all(ws, self.read_json())
            self.send_json(200, {"job": job.id})
            return
        if path == "/api/induced" and method == "POST":
            body = self.read_json()
            self.send_json(200, _induced(ws, body, body.get("abstract")))
            return
        if path == "/api/abstract_trace" and method == "POST":
            body = self.read_json()
            spec, cfg = ws.spec_and_cfg(body)
            trace = body.get("trace")
            if not isinstance(trace, list) or not all(isinstance(t, dict) for t in trace):
                raise ApiError(400, "'trace' must be a list of trace states")
            fn = _viz_func("abstract_trace")
            ir = _spec_ir(ws, spec, cfg)
            refs = _func("refinement", "refinements")(ir, spec_dir=str(spec.parent))
            want = body.get("abstract")
            refs = [r for r in refs if not want or r.abstract_module == want]
            if not refs:
                raise ApiError(404, "no refinement found for this model")
            from .results import TraceState

            states = [TraceState(**{k: v for k, v in t.items() if k in TraceState.__dataclass_fields__}) for t in trace]
            try:
                out = fn(str(spec), str(cfg) if cfg else None, refs[0], states)
            except Exception as exc:  # noqa: BLE001
                raise _tool_error(exc) from exc
            self.send_json(200, {"abstract_module": refs[0].abstract_module, "states": to_jsonable(out)})
            return
        if path == "/api/design" and method == "POST":
            body = self.read_json()
            spec, cfg = ws.spec_and_cfg(body)
            _, design = _design(ws, spec, cfg)
            render = _render_func("design_diagram")
            mm = None
            if render is not None:
                try:
                    mm = render(design)
                except Exception:  # noqa: BLE001
                    mm = None
            self.send_json(200, {"design": to_jsonable(design), "mermaid": mm})
            return
        if path == "/api/events" and method == "POST":
            body = self.read_json()
            spec, cfg = ws.spec_and_cfg(body)
            trace = body.get("trace")
            if not isinstance(trace, list) or not all(isinstance(t, dict) for t in trace):
                raise ApiError(400, "'trace' must be a list of trace states")
            _design(ws, spec, cfg)  # surfaces 501 when tlaviz.design is missing
            self.send_json(200, _trace_extras(ws, spec, cfg, trace))
            return
        if path == "/api/tour" and method == "POST":
            job = _start_tour(ws, self.read_json())
            self.send_json(200, {"job": job.id})
            return
        if path == "/api/lifecycle" and method == "POST":
            job = _start_lifecycle(ws, self.read_json())
            self.send_json(200, {"job": job.id})
            return
        if path == "/api/lifecycle/candidates" and method == "POST":
            data, hit = _lifecycle_candidates(ws, self.read_json())
            self.send_json(200, {**data, "cached": hit})
            return
        if path == "/api/proof" and method == "POST":
            job = _start_proof(ws, self.read_json())
            self.send_json(200, {"job": job.id})
            return
        if path == "/api/explain" and method == "POST":
            data, _ = _explain(ws, self.read_json())
            self.send_json(200, data)
            return
        if path == "/api/pcal" and method == "POST":
            self.send_json(200, _pcal(ws, self.read_json()))
            return
        if path == "/api/export" and method in ("GET", "HEAD"):
            kind = query.get("kind") or "review"
            if kind not in ("review", "reference"):
                raise ApiError(400, "'kind' must be 'review' or 'reference'")
            model_view = query.get("cfg") == "@model"
            spec, cfg = ws.spec_and_cfg({"path": query.get("path"), "cfg": None if model_view else query.get("cfg")})
            if kind == "reference":
                data, _ = _analyze(ws, spec, cfg)
                if data.get("markdown") is None:
                    raise ApiError(501, data.get("markdown_error") or "Markdown rendering unavailable")
                payload = data["markdown"].encode("utf-8")
                name = spec.stem + ".md"
            else:
                payload = _review_export(ws, spec, None if model_view or not query.get("cfg") else cfg).encode("utf-8")
                name = spec.stem + ".review.md"
            self.send_response(200)
            self.send_header("Content-Type", "text/markdown; charset=utf-8")
            self.send_header("Content-Length", str(len(payload)))
            self.send_header("Content-Disposition", f"attachment; filename=\"{name}\"; filename*=UTF-8''{quote(name)}")
            self.send_header("Cache-Control", "no-store")
            self._common_headers()
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(payload)
            return
        raise ApiError(404 if method in ("GET", "HEAD", "POST", "PUT") else 405, f"no such endpoint: {method} {path}")


def _allowed_hosts(host: str) -> set[str] | None:
    h = host.strip("[]").lower()
    if h in ("", "0.0.0.0", "::"):
        return None  # bound to all interfaces: cannot know the public name
    return LOOPBACK_HOSTS | {h} if h in LOOPBACK_HOSTS else {h}


def make_server(root: str, host: str = "127.0.0.1", port: int = 8765) -> ThreadingHTTPServer:
    """Create (but do not start) the tlaviz HTTP server.  ``port=0`` picks a free port."""
    workspace = Workspace(root)
    handler = type(
        "TlavizHandler",
        (Handler,),
        {"workspace": workspace, "allowed_hosts": _allowed_hosts(host)},
    )
    server_cls = ThreadingHTTPServer
    if ":" in host:
        import socket

        server_cls = type("TlavizServer6", (ThreadingHTTPServer,), {"address_family": socket.AF_INET6})
    server = server_cls((host, port), handler)
    server.daemon_threads = True
    server.workspace = workspace  # type: ignore[attr-defined]
    return server


def serve(root: str, *, host: str = "127.0.0.1", port: int = 8765, open_browser: bool = True) -> None:
    """Run the tlaviz web app until interrupted (Ctrl+C)."""
    server = make_server(root, host, port)
    real_port = server.server_address[1]
    shown = "localhost" if host in ("127.0.0.1", "localhost") else (f"[{host}]" if ":" in host else host)
    url = f"http://{shown}:{real_port}/"
    print(f"tlaviz {__version__} serving {server.workspace.root} at {url}  (Ctrl+C to stop)", flush=True)  # type: ignore[attr-defined]
    if host in ("0.0.0.0", "::"):
        print("warning: listening on all interfaces; anyone on your network can edit files and run TLC.", flush=True)
    # Warm up the (slow, JVM-based) health probe in the background.
    threading.Thread(target=server.workspace.health, daemon=True).start()  # type: ignore[attr-defined]
    if open_browser:
        threading.Timer(0.4, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nshutting down", flush=True)
    finally:
        server.workspace.cancel_all()  # type: ignore[attr-defined]
        server.server_close()


__all__ = ["make_server", "serve", "Workspace", "Handler"]
