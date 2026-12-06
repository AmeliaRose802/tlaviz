"""Reviewer check marks ("I have reviewed this rule/step").

A mark records a *fingerprint* of what was reviewed: the verbatim source of the
definition plus every user definition it depends on (transitively).  When any of
those change - e.g. an AI edits the rule or a helper it uses - the mark becomes
*stale*: the item is shown again together with what changed.  A mark can never
silently cover a different formula than the one the reviewer read.

Marks are stored outside the user's folder, in
``$TLAVIZ_DATA_DIR`` or ``~/.local/share/tlaviz/reviews/<hash of spec path>.json``.
"""

from __future__ import annotations

import hashlib
import json
import os
import tempfile
import time
from pathlib import Path
from typing import Any

from .ir import SpecIR

KINDS = ("rule", "step", "variable", "setup", "proof")


def _defs(spec: SpecIR) -> dict:
    out: dict = {}
    for mod in spec.modules.values():
        for d in mod.definitions:
            out.setdefault(d.name, d)
    return out


def dependency_sources(spec: SpecIR, name: str) -> dict[str, str] | None:
    """Verbatim source of ``name`` and of every user definition it uses (transitively), by name."""
    defs = _defs(spec)
    if name not in defs:
        return None
    out: dict[str, str] = {}
    todo = [name]
    while todo:
        n = todo.pop()
        if n in out or n not in defs:
            continue
        d = defs[n]
        out[n] = d.source
        todo.extend(c for c in d.calls if c in defs and c not in out)
    return dict(sorted(out.items()))


def fingerprint(sources: dict[str, str]) -> str:
    h = hashlib.sha256()
    for n, src in sorted(sources.items()):
        h.update(n.encode())
        h.update(b"\0")
        h.update(" ".join(src.split()).encode())  # whitespace-only edits do not invalidate a review
        h.update(b"\1")
    return h.hexdigest()


def item_sources(spec: SpecIR, kind: str, name: str) -> dict[str, str] | None:
    """What a mark of ``kind``/``name`` covers.  Rules, steps and proofs are definitions."""
    if kind in ("rule", "step", "proof"):
        return dependency_sources(spec, name)
    if kind == "variable":
        for mod in spec.modules.values():
            for v in mod.variables:
                if v.name == name:
                    return {name: f"VARIABLE {name}" + (f" \\* {v.doc}" if v.doc else "")}
        return None
    if kind == "setup":
        try:
            return {name: Path(name).read_text(encoding="utf-8", errors="replace")}
        except OSError:
            return None
    raise ValueError(f"unknown mark kind: {kind}")


def data_dir() -> Path:
    base = os.environ.get("TLAVIZ_DATA_DIR")
    root = Path(base) if base else Path.home() / ".local" / "share" / "tlaviz"
    return root / "reviews"


def marks_file(spec_path: str) -> Path:
    key = hashlib.sha256(str(Path(spec_path).resolve()).encode()).hexdigest()[:24]
    return data_dir() / f"{key}.json"


def load_marks(spec_path: str) -> dict[str, Any]:
    p = marks_file(spec_path)
    try:
        data = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {"spec": str(Path(spec_path).resolve()), "marks": {}}
    if not isinstance(data, dict) or not isinstance(data.get("marks"), dict):
        return {"spec": str(Path(spec_path).resolve()), "marks": {}}
    return data


def _save(spec_path: str, data: dict[str, Any]) -> None:
    p = marks_file(spec_path)
    p.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=p.parent, prefix=".marks-", suffix=".json")
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        json.dump(data, fh, indent=1, sort_keys=True)
    os.replace(tmp, p)


def set_mark(spec_path: str, spec: SpecIR, kind: str, name: str, *, reviewed: bool, note: str | None = None) -> dict:
    """Mark (or unmark) an item as reviewed, recording the fingerprint of what it currently is."""
    if kind not in KINDS:
        raise ValueError(f"unknown mark kind: {kind}")
    data = load_marks(spec_path)
    key = f"{kind}:{name}"
    if not reviewed:
        data["marks"].pop(key, None)
        _save(spec_path, data)
        return {"key": key, "reviewed": False}
    sources = item_sources(spec, kind, name)
    if sources is None:
        raise KeyError(f"{kind} {name!r} not found in the spec")
    entry = {
        "kind": kind,
        "name": name,
        "fingerprint": fingerprint(sources),
        "sources": sources,
        "note": note or "",
        "reviewed_at": int(time.time()),
    }
    data["marks"][key] = entry
    _save(spec_path, data)
    return {"key": key, "reviewed": True, "stale": False}


def mark_status(spec_path: str, spec: SpecIR) -> dict[str, dict]:
    """Current status of every mark: reviewed / stale (what changed) / gone (item no longer exists)."""
    out: dict[str, dict] = {}
    for key, entry in sorted(load_marks(spec_path)["marks"].items()):
        kind, name = entry.get("kind"), entry.get("name")
        try:
            now = item_sources(spec, kind, name)
        except ValueError:
            continue
        old = entry.get("sources") or {}
        if now is None:
            out[key] = {"kind": kind, "name": name, "state": "gone", "note": entry.get("note", ""),
                        "reviewed_at": entry.get("reviewed_at")}
            continue
        if fingerprint(now) == entry.get("fingerprint"):
            out[key] = {"kind": kind, "name": name, "state": "reviewed", "note": entry.get("note", ""),
                        "reviewed_at": entry.get("reviewed_at")}
            continue
        norm = lambda s: " ".join(s.split())  # noqa: E731
        changed = sorted(n for n in set(old) | set(now) if norm(old.get(n, "")) != norm(now.get(n, "")))
        out[key] = {
            "kind": kind, "name": name, "state": "stale", "note": entry.get("note", ""),
            "reviewed_at": entry.get("reviewed_at"),
            "changed": [{"name": n, "before": old.get(n), "after": now.get(n)} for n in changed],
        }
    return out
