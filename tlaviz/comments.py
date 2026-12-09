"""Review comment threads shared between a human reviewer and the agent editing the spec.

Threads live in the spec's folder, ``<spec dir>/.tlaviz/comments.json``, so the
agent iterating on the spec (e.g. Copilot in VS Code) can read them, reply with
``tlaviz comments reply``, and the reviewer sees the replies in the web UI.

Each thread is anchored to something concrete - a rule, step, variable, setup,
proof, or a line range of a ``.tla`` file - and records the verbatim source it
was about.  When that source changes later, the thread says so and shows the
before/after text, so the reviewer can check that the agent's reply matches what
it actually changed.

Status: ``open`` (waiting for the agent) -> ``answered`` (the agent replied) ->
``resolved`` (only the reviewer resolves; a new reviewer message re-opens).
"""

from __future__ import annotations

import json
import os
import tempfile
import time
from pathlib import Path
from typing import Any

from .ir import SpecIR
from .marks import fingerprint, item_sources, setup_name

ANCHOR_KINDS = ("rule", "step", "variable", "setup", "proof", "lines", "spec")
REVIEWER = "reviewer"


def comments_file(spec_path: str) -> Path:
    return Path(spec_path).resolve().parent / ".tlaviz" / "comments.json"


def load(spec_path: str) -> dict[str, Any]:
    p = comments_file(spec_path)
    try:
        data = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {"version": 1, "threads": []}
    if not isinstance(data, dict) or not isinstance(data.get("threads"), list):
        return {"version": 1, "threads": []}
    return data


def _save(spec_path: str, data: dict[str, Any]) -> None:
    p = comments_file(spec_path)
    p.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=p.parent, prefix=".comments-", suffix=".json")
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        json.dump(data, fh, indent=2, sort_keys=False)
        fh.write("\n")
    os.replace(tmp, p)


def _line_source(spec_path: str, file: str, start: int, end: int) -> str | None:
    path = Path(spec_path).resolve().parent / file
    try:
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return None
    if start < 1 or end < start or end > len(lines):
        return None
    return "\n".join(lines[start - 1:end])


def anchor_sources(spec_path: str, spec: SpecIR | None, anchor: dict) -> dict[str, str] | None:
    kind = anchor.get("kind")
    if kind == "spec":
        return {}
    if kind == "lines":
        src = _line_source(spec_path, anchor["file"], int(anchor["start"]), int(anchor["end"]))
        return None if src is None else {f"{anchor['file']}:{anchor['start']}-{anchor['end']}": src}
    if kind == "setup":
        return item_sources(spec, kind, anchor["name"], base_dir=Path(spec_path).resolve().parent)  # type: ignore[arg-type]
    if spec is None:
        return None
    return item_sources(spec, kind, anchor["name"])


def _next_id(data: dict) -> str:
    n = 0
    for t in data["threads"]:
        tid = str(t.get("id", ""))
        if tid.startswith("T") and tid[1:].isdigit():
            n = max(n, int(tid[1:]))
    return f"T{n + 1}"


def _spec_name(spec_path: str) -> str:
    return Path(spec_path).name


def add_thread(spec_path: str, spec: SpecIR | None, anchor: dict, text: str, *, author: str = REVIEWER,
               setup: str | None = None) -> dict:
    """Start a thread anchored to ``anchor`` ({"kind": ..., "name": ...} or a line range)."""
    kind = anchor.get("kind")
    if kind not in ANCHOR_KINDS:
        raise ValueError(f"unknown anchor kind: {kind}")
    if not text.strip():
        raise ValueError("empty comment")
    if kind == "setup":
        anchor = {**anchor, "name": setup_name(spec_path, anchor["name"])}
    sources = anchor_sources(spec_path, spec, anchor)
    if sources is None:
        raise KeyError(f"cannot find {kind} {anchor.get('name') or anchor}")
    data = load(spec_path)
    thread = {
        "id": _next_id(data),
        "spec": _spec_name(spec_path),
        "setup": setup,
        "anchor": {**anchor, "fingerprint": fingerprint(sources), "sources": sources},
        "status": "open",
        "messages": [{"author": author, "text": text.strip(), "at": int(time.time())}],
    }
    data["threads"].append(thread)
    _save(spec_path, data)
    return thread


def _find(data: dict, thread_id: str) -> dict:
    for t in data["threads"]:
        if t.get("id") == thread_id:
            return t
    raise KeyError(f"no comment thread {thread_id}")


def reply(spec_path: str, thread_id: str, text: str, *, author: str) -> dict:
    """Add a message.  A non-reviewer reply marks the thread answered; a reviewer reply re-opens it."""
    if not text.strip():
        raise ValueError("empty reply")
    data = load(spec_path)
    t = _find(data, thread_id)
    t["messages"].append({"author": author, "text": text.strip(), "at": int(time.time())})
    t["status"] = "open" if author == REVIEWER else "answered"
    _save(spec_path, data)
    return t


def set_status(spec_path: str, thread_id: str, status: str) -> dict:
    if status not in ("open", "resolved"):
        raise ValueError("status must be 'open' or 'resolved'")
    data = load(spec_path)
    t = _find(data, thread_id)
    t["status"] = status
    _save(spec_path, data)
    return t


def threads_with_state(spec_path: str, spec: SpecIR | None) -> list[dict]:
    """All threads of this spec, each with ``changed`` (anchored source differs from when it was written)."""
    out = []
    norm = lambda s: " ".join((s or "").split())  # noqa: E731
    for t in load(spec_path)["threads"]:
        if t.get("spec") != _spec_name(spec_path):
            continue
        anchor = t.get("anchor") or {}
        try:
            now = anchor_sources(spec_path, spec, anchor)
        except (KeyError, ValueError):
            now = None
        old = anchor.get("sources") or {}
        if now is None:
            state, changed = "gone", []
        elif fingerprint(now) == anchor.get("fingerprint"):
            state, changed = "same", []
        else:
            state = "changed"
            changed = [{"name": n, "before": old.get(n), "after": now.get(n)}
                       for n in sorted(set(old) | set(now)) if norm(old.get(n)) != norm(now.get(n))]
        out.append({**t, "anchor_state": state, "changed": changed, "current_sources": now or {}})
    return out


def _anchor_label(a: dict) -> str:
    if a.get("kind") == "lines":
        return f"lines {a['start']}-{a['end']} of {a['file']}"
    if a.get("kind") == "spec":
        return "the whole spec"
    return f"{a.get('kind')} {a.get('name')}"


def to_markdown(spec_path: str, spec: SpecIR | None, *, only_open: bool = False) -> str:
    """Agent-friendly listing: each thread with its conversation and the CURRENT source it is about."""
    threads = threads_with_state(spec_path, spec)
    if only_open:
        threads = [t for t in threads if t["status"] == "open"]
    lines = [f"# Review comments on {_spec_name(spec_path)}", ""]
    if not threads:
        lines.append("No open review comments." if only_open else "No review comments.")
        return "\n".join(lines) + "\n"
    for t in threads:
        a = t["anchor"]
        lines.append(f"## {t['id']} [{t['status']}] on {_anchor_label(a)}"
                     + (f" (setup {t['setup']})" if t.get("setup") else ""))
        if t["anchor_state"] == "changed":
            lines.append("*The anchored source changed since this thread started.*")
        elif t["anchor_state"] == "gone":
            lines.append("*What this thread is about no longer exists in the spec.*")
        lines.append("")
        for m in t["messages"]:
            lines.append(f"- **{m['author']}**: {m['text']}")
        cur = t.get("current_sources") or {}
        if cur:
            lines += ["", "Current source:", "", "```tla"]
            for n, src in cur.items():
                lines.append(src)
            lines += ["```"]
        lines.append("")
    return "\n".join(lines)


AGENT_INSTRUCTIONS = """\
## TLA+ review comments (tlaviz)

A human reviews these TLA+ specs with tlaviz and leaves comment threads in
`.tlaviz/comments.json` next to each spec. Before you report a spec change as done:

1. Run `tlaviz comments list <Spec>.tla --open` and read every open thread. Each
   thread names the rule/step/lines it is about and shows their current source.
2. Address each thread in the spec (or explain why not), then reply on it:
   `tlaviz comments reply <Spec>.tla <ThreadId> "<what you changed and where>" --author agent`
3. Never resolve threads yourself and never edit `.tlaviz/comments.json` by hand;
   the reviewer resolves threads after checking your change.
4. Re-run the model checker for the affected setups and mention the result in your reply.
"""
