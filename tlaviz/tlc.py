"""TLC model checker integration.

Everything here drives the official TLC (``tla2tools.jar``) as a subprocess in
``-tool`` mode and parses its framed output::

    @!@!@STARTMSG <code>:<severity> @!@!@
    <body>
    @!@!@ENDMSG <code> @!@!@

Messages can nest (e.g. a 1000 "unexpected exception" wrapping a 5001 cfg
error).  Severity: 0 info, 1 error, 2 TLC bug, 3 warning, 4 state.  The message
codes used below were verified against TLC 2.19 by provoking each case (see the
fixtures under ``tests/fixtures/tlc``):

=====  ==================================================  =====================
code   meaning                                             tlaviz status
=====  ==================================================  =====================
2193   model checking completed, no error                  ``ok``
2110   invariant violated (behavior follows)               ``invariant_violated``
2107   invariant violated by an initial state              ``invariant_violated``
2112   action property violated                            ``property_violated``
2108   property violated by an initial state               ``property_violated``
2116   temporal properties violated (counter-example)      ``property_violated``
2114   deadlock reached                                    ``deadlock``
2104   assumption is false                                 ``assumption_failed``
3002   parsing or semantic analysis failed (SANY)          ``parse_error``
2171,  parse failures                                      ``parse_error``
4000-2
other  any other severity 1/2 message, e.g. 1000 general   ``error``
       exception, 2105 assumption evaluation failed,
       2132 Assert failed, 2179 division by zero,
       2229/5001/2222-2245 configuration errors
2121   "The behavior up to this point is:" (trace header)
2264   "The following behavior constitutes a counter-example:"
2217   one trace state  ``N: <Action line .. of module M>`` + state
2218   ``N: Stuttering``
2122   ``N: Back to state: <Action ...>`` (lasso; N = index looped back to)
2103   nested expression positions of an evaluation error
2199   final statistics; 2200 progress; 2194 search depth; 2186 finished
2201/2202 coverage block; 2772 action / 2773 init coverage ``<A loc>: distinct:found``
=====  ==================================================  =====================

A run stopped by ``cancel_event`` has status ``cancelled``; one stopped by its
timeout has status ``timeout``.

TLC's exit code (``tlc2.output.EC.ExitStatus``) is used as a cross-check: 0 ok,
10 assumption, 11 deadlock, 12 safety, 13 liveness, 14 assert, 75-77 evaluation
failures, 150 spec parse error, 151 cfg error, 152/153/255 other errors.

State graphs and step-by-step exploration run TLC on a generated *wrapper
module* placed in a private temporary directory; the user's spec directory is
put on SANY's library path (``-DTLA-Library``) so nothing is ever written next
to the user's files.  See :func:`state_graph`, :func:`initial_states` and
:func:`successors` for the exact semantics.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable
from pathlib import Path

from .ir import Diagnostic
from .results import CoverageItem, GraphEdge, GraphNode, StateGraph, TLCResult, TraceState
from .tlc_values import (
    canonical_state,
    contains_negative,
    contains_raw as _has_raw,
    format_value,
    format_value_portable,
    model_values_in,
    parse_state,
    parse_value,
    validate_value,
)
from .tlc_flatten import FLAT_NEXT
from .tools import ToolNotFound, find_tla2tools, java_cmd

__all__ = [
    "TLCError",
    "run_tlc",
    "parse_tool_output",
    "parse_value",
    "format_value",
    "parse_state",
    "parse_dot",
    "state_id",
    "Successor",
    "state_graph",
    "initial_states",
    "successors",
    "translate_pluscal",
]

WRAPPER_MODULE = "TLAVizWrapper"


class TLCError(RuntimeError):
    """Raised by the exploration helpers when TLC could not produce the answer."""

    def __init__(self, message: str, result: TLCResult | None = None):
        super().__init__(message)
        self.result = result


# =========================================================================== message framing

_MARK_RE = re.compile(r"@!@!@(STARTMSG (\d+):(\d+)|ENDMSG (\d+)) @!@!@\r?\n?")


class _Msg:
    __slots__ = ("code", "severity", "parts", "children")

    def __init__(self, code: int, severity: int):
        self.code = code
        self.severity = severity
        self.parts: list[str] = []
        self.children: list[_Msg] = []

    @property
    def body(self) -> str:
        return "".join(self.parts)

    def codes(self) -> set[int]:
        out = {self.code}
        for c in self.children:
            out |= c.codes()
        return out


def _split_messages(text: str) -> list[_Msg | str]:
    """Top-level sequence of messages and unframed text chunks."""
    top: list[_Msg | str] = []
    stack: list[_Msg] = []
    pos = 0

    def add_text(s: str) -> None:
        if not s:
            return
        if stack:
            for m in stack:  # nested text belongs to every enclosing body
                m.parts.append(s)
        else:
            top.append(s)

    for m in _MARK_RE.finditer(text):
        add_text(text[pos : m.start()])
        pos = m.end()
        if m.group(2) is not None:
            msg = _Msg(int(m.group(2)), int(m.group(3)))
            if stack:
                stack[-1].children.append(msg)
            else:
                top.append(msg)
            stack.append(msg)
        else:
            code = int(m.group(4))
            # Pop up to and including the matching message (tolerate missing ENDs).
            for depth in range(len(stack) - 1, -1, -1):
                if stack[depth].code == code:
                    del stack[depth:]
                    break
    add_text(text[pos:])
    return top



# =========================================================================== output parsing

_VIOLATION_STATUS = {
    2110: "invariant_violated",
    2107: "invariant_violated",
    2112: "property_violated",
    2108: "property_violated",
    2116: "property_violated",
    2114: "deadlock",
    2104: "assumption_failed",
    3002: "parse_error",
    2171: "parse_error",
    4000: "parse_error",
    4001: "parse_error",
    4002: "parse_error",
}
_TRACE_HEADERS = {2121, 2264}
_TRACE_CODES = {2217, 2218, 2122}
_CONFIG_ERROR_CODES = set(range(2222, 2246)) | {2280, 2281, 5001}

# exit code -> statuses consistent with it
_EXIT_STATUS = {
    0: {"ok"},
    10: {"assumption_failed", "error"},
    11: {"deadlock"},
    12: {"invariant_violated"},
    13: {"property_violated", "error"},
    14: {"error"},
    75: {"error"},
    76: {"error"},
    77: {"error"},
    150: {"parse_error"},
    151: {"error"},
    152: {"error"},
    153: {"error"},
    255: {"error"},
}

_LOC = r"line \d+, col \d+ to line \d+, col \d+ of module [A-Za-z0-9_]+"
_STATE_HDR_RE = re.compile(r"(\d+): (.*)")
# TLC appends " (l1 c1 l2 c2)" - the sub-expression an action was split from - to
# some action locations (e.g. after splitting \E over a constant set).
_SUB = r"(?: \(\d+ \d+ \d+ \d+\))?"
_ACTION_RE = re.compile(rf"<(.+?) ({_LOC}){_SUB}>\Z")
_BACK_RE = re.compile(rf"(\d+): Back to state: <(.+?) ({_LOC}){_SUB}>\s*\Z")
_BACK_PLAIN_RE = re.compile(r"(\d+): Back to state(?:: (.*))?\s*\Z", re.DOTALL)
_STUTTER_RE = re.compile(r"(\d+): Stuttering\s*\Z")
_COVERAGE_RE = re.compile(rf"<(.+?) ({_LOC}){_SUB}>: (\d+):(\d+)\s*\Z")
_NUM = r"([\d,]+)"


def _num(s: str) -> int:
    return int(s.replace(",", ""))


def _parse_trace_state(msg: _Msg, prev: TraceState | None, trace: list[TraceState]) -> TraceState:
    body = msg.body
    raw = body.strip("\n")
    index = (prev.index + 1) if prev else 1
    if msg.code == 2218:
        m = _STUTTER_RE.match(raw.strip())
        st = TraceState(
            index=int(m.group(1)) if m else index,
            action=None,
            raw=raw,
            kind="stuttering",
            values=dict(prev.values) if prev else {},
        )
        return st
    if msg.code == 2122:
        m = _BACK_RE.match(raw.strip())
        back_to: int | None = None
        action = loc = None
        if m:
            back_to, action, loc = int(m.group(1)), m.group(2), m.group(3)
        else:
            m2 = _BACK_PLAIN_RE.match(raw.strip())
            if m2:
                back_to = int(m2.group(1))
        values: dict = {}
        if back_to is not None:
            for t in trace:
                if t.index == back_to and t.kind == "state":
                    values = dict(t.values)
                    break
        return TraceState(
            index=index, action=action, action_loc=loc, raw=raw, kind="back_to_state", back_to=back_to, values=values
        )
    # 2217: "N: <Action loc>\n<state>"
    first, _, rest = raw.partition("\n")
    m = _STATE_HDR_RE.match(first)
    action = loc = None
    if m:
        index = int(m.group(1))
        hdr = m.group(2).strip()
        am = _ACTION_RE.match(hdr)
        if am:
            action, loc = am.group(1), am.group(2)
        elif hdr == "<Initial predicate>":
            action = None
        elif hdr.startswith("<") and hdr.endswith(">"):
            action = hdr[1:-1]
        state_text = rest
    else:
        state_text = raw
    if index == 1 and action is not None and loc is not None:
        action = None  # the initial state has no action (loc kept for reference)
    values = parse_state(state_text)
    return TraceState(index=index, action=action, action_loc=loc, values=values or {}, raw=raw)


def _fill_changed(trace: list[TraceState]) -> None:
    prev: TraceState | None = None
    for st in trace:
        if prev is not None and st.kind != "stuttering":
            names = sorted(set(prev.values) | set(st.values))
            st.changed = [n for n in names if prev.values.get(n) != st.values.get(n)]
        prev = st


def _first_line(s: str) -> str:
    for line in s.strip().splitlines():
        if line.strip():
            return line.strip()
    return ""


def _error_summary(msg: _Msg) -> str:
    if msg.code == 1000 and msg.children:
        nested = msg.children[0].body.strip()
        if nested:
            return " ".join(nested.split())
    body = msg.body.strip()
    m = re.search(r"The exception was a [\w.$]+\s*\n?:\s*(.*)", body, re.DOTALL)
    if m and m.group(1).strip():
        body = m.group(1).strip()
    text = " ".join(body.split())
    return text if len(text) <= 400 else text[:397] + "..."


_SANY_NOISE_RE = re.compile(r"^(Parsing file |Semantic processing of module |\s*$)")
_SANY_HEADER_RE = re.compile(r"^(\*\*\*Parse Error\*\*\*|Semantic errors:|\*\*\* Errors: \d+|Residual stack trace follows:)$")


def parse_tool_output(text: str, exit_code: int | None = None) -> TLCResult:
    """Parse the complete output of ``tlc2.TLC -tool`` into a :class:`TLCResult`.

    ``exit_code`` (optional) is cross-checked against the parsed outcome; an
    inconsistency turns the status into ``error`` with an explanatory message.
    """
    items = _split_messages(text)
    result = TLCResult(status="error", output=text, exit_code=exit_code)
    stats = result.stats

    primary: _Msg | None = None
    fallback_error: _Msg | None = None
    success = False
    finished = False
    trace: list[TraceState] = []
    collecting = False
    trace_done = False
    coverage: list[CoverageItem] = []
    pending_cov: list[CoverageItem] = []
    sany_chunks: list[str] = []
    in_sany = False
    progress_depth: int | None = None

    for it in items:
        if isinstance(it, str):
            if in_sany:
                sany_chunks.append(it)
            continue
        code = it.code
        body = it.body
        if code == 2220:
            in_sany = True
            continue
        if code == 2219:
            in_sany = False
            continue

        if code in _TRACE_CODES:
            if collecting or (not trace_done and not trace and primary is not None):
                prev = trace[-1] if trace else None
                trace.append(_parse_trace_state(it, prev, trace))
                collecting = True
            continue
        if collecting and trace:
            collecting = False
            trace_done = True
        if code in _TRACE_HEADERS:
            if not trace_done and not trace:
                collecting = True
            continue

        if code == 2193:
            success = True
        elif code == 2186:
            finished = True
            m = re.search(r"Finished in (.+?) at", body)
            if m:
                ms = 0
                matched = False
                for num, unit in re.findall(r"(\d+)\s*(ms|min|h|s)\b", m.group(1)):
                    matched = True
                    ms += int(num) * {"ms": 1, "s": 1000, "min": 60_000, "h": 3_600_000}[unit]
                if matched:
                    stats.duration_ms = ms
        elif code in (2199, 2200):
            g = re.search(_NUM + r" states generated", body)
            d = re.search(_NUM + r" distinct states found", body)
            q = re.search(_NUM + r" states left on queue", body)
            if g:
                stats.generated = _num(g.group(1))
            if d:
                stats.distinct = _num(d.group(1))
            if q:
                stats.left_on_queue = _num(q.group(1))
            p = re.match(r"Progress\((\d+)\)", body.strip())
            if p:
                progress_depth = int(p.group(1))
        elif code == 2194:
            m = re.search(r"is (\d+)", body)
            if m:
                stats.depth = int(m.group(1))
        elif code == 2201:
            pending_cov = []
        elif code == 2202:
            coverage = pending_cov  # only complete coverage blocks count
            pending_cov = []
        elif code in (2772, 2773):
            m = _COVERAGE_RE.match(body.strip())
            if m:
                pending_cov.append(
                    CoverageItem(
                        action=m.group(1),
                        loc=m.group(2),
                        distinct=int(m.group(3)),
                        found=int(m.group(4)),
                        kind="init" if code == 2773 else "action",
                    )
                )

        if it.severity in (1, 2) and code not in _TRACE_HEADERS:
            result.errors.append(body.strip("\n"))
            if primary is None:
                if code == 2103:
                    fallback_error = fallback_error or it
                else:
                    primary = it

    if stats.depth is None and progress_depth is not None:
        stats.depth = progress_depth
    if primary is None and fallback_error is not None:
        primary = fallback_error

    sany_text = "".join(sany_chunks)
    sany_lines = [ln for ln in sany_text.splitlines() if not _SANY_NOISE_RE.match(ln)]
    sany_errors = "\n".join(sany_lines).strip()

    if primary is not None:
        code = primary.code
        status = _VIOLATION_STATUS.get(code, "error")
        result.status = status
        body = primary.body.strip()
        if code in (2110, 2112):
            m = re.match(r"(?:Invariant|Action property) (\S+) is violated", body)
            result.violated = m.group(1) if m else None
            result.summary = _first_line(body)
        elif code in (2107, 2108):
            m = re.match(r"(?:Invariant|Property) (\S+) is violated by the initial state:\n?(.*)", body, re.DOTALL)
            if m:
                result.violated = m.group(1)
                values = parse_state(m.group(2))
                if not trace:
                    trace = [TraceState(index=1, action=None, values=values or {}, raw=m.group(2).strip("\n"))]
            result.summary = _first_line(body).rstrip(":") + "."
        elif code == 2116:
            result.summary = "Temporal properties were violated."
        elif code == 2114:
            result.summary = "Deadlock reached."
        elif code == 2104:
            result.summary = _first_line(body)
        elif status == "parse_error":
            if sany_errors:
                result.errors.insert(0, sany_errors)
                detail = [ln.strip() for ln in sany_lines if ln.strip() and not _SANY_HEADER_RE.match(ln.strip())]
                result.summary = "Spec parsing failed: " + " ".join(detail[:2] or [_first_line(body)])
            else:
                result.summary = "Spec parsing failed: " + _first_line(body)
        elif code in _CONFIG_ERROR_CODES or (primary.codes() & _CONFIG_ERROR_CODES):
            result.summary = "Configuration error: " + _error_summary(primary)
        elif code == 2132:
            result.summary = "Assertion failed: " + " ".join(body.split("\n", 1)[-1].split())
        else:
            result.summary = _error_summary(primary)
    elif success:
        result.status = "ok"
        result.summary = "No error found"
        if stats.distinct is not None:
            result.summary += f" ({stats.distinct} distinct states"
            if stats.generated is not None:
                result.summary += f", {stats.generated} generated"
            if stats.depth is not None:
                result.summary += f", depth {stats.depth}"
            result.summary += ")"
        result.summary += "."
    else:
        result.status = "error"
        tail = "\n".join(ln for ln in "".join(x for x in items if isinstance(x, str)).splitlines() if ln.strip())
        if sany_errors:
            result.errors.insert(0, sany_errors)
        elif tail.strip():
            result.errors.append(tail.strip()[-4000:])
        result.summary = (
            "TLC finished without reporting a result." if finished else "TLC did not finish (no result reported)."
        )

    _fill_changed(trace)
    result.trace = trace
    result.coverage = coverage

    if result.status in ("invariant_violated", "property_violated", "deadlock") and trace:
        result.summary += f" Trace: {len(trace)} state{'s' if len(trace) != 1 else ''}."

    if exit_code is not None and exit_code in _EXIT_STATUS:
        if result.status not in _EXIT_STATUS[exit_code]:
            msg = f"tlaviz: TLC exit code {exit_code} is inconsistent with the parsed outcome '{result.status}'."
            result.errors.append(msg)
            if result.status != "error":
                result.summary = f"{result.summary} [{msg}]"
                result.status = "error"
    elif exit_code is not None and exit_code != 0 and result.status == "ok":
        result.status = "error"
        result.errors.append(f"tlaviz: TLC exited with unexpected code {exit_code}.")
        result.summary = f"TLC exited with code {exit_code}."
    return result


# =========================================================================== running TLC


def _default_cfg(spec_path: str) -> str:
    return str(Path(spec_path).with_suffix(".cfg"))


def coverage_heap() -> str:
    """Java heap for runs with ``-coverage``: TLC's coverage profiler keeps per-expression
    cost records that can need several GB on large specs (a 1 GB heap ran out of memory on
    a 6k-state model whose 1 GB plain run is fine).  Half the available RAM, at least 1 GB
    and at most 8 GB; ``TLAVIZ_TLC_HEAP`` (e.g. ``4g``) overrides."""
    env = os.environ.get("TLAVIZ_TLC_HEAP", "").strip()
    if re.fullmatch(r"\d+[mMgG]", env):
        return env.lower()
    avail_mb = None
    try:
        with open("/proc/meminfo", encoding="ascii") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    avail_mb = int(line.split()[1]) // 1024
                    break
    except (OSError, ValueError, IndexError):
        avail_mb = None
    if avail_mb is None:
        try:
            avail_mb = os.sysconf("SC_AVPHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") // (1024 * 1024)
        except (ValueError, OSError, AttributeError):
            return "1g"
    return f"{max(1024, min(8192, avail_mb // 2))}m"


def _execute(
    args: list[str],
    *,
    workdir: str,
    jvm_args: list[str] | None = None,
    heap: str = "1g",
    timeout: float | None = None,
    on_output: Callable[[str], None] | None = None,
    cancel_event: threading.Event | None = None,
    main_class: str = "tlc2.TLC",
) -> tuple[str, int | None, str | None, list[str]]:
    """Run a TLA+ tool streaming its merged stdout/stderr.

    Returns ``(output, exit_code, interruption, command)`` where ``interruption``
    is ``None``, ``"cancelled"`` or ``"timeout"``.
    """
    java_tmp = os.path.join(workdir, "java-tmp")
    os.makedirs(java_tmp, exist_ok=True)
    cmd = java_cmd(main_class, args, heap=heap, jvm_args=[f"-Djava.io.tmpdir={java_tmp}", *(jvm_args or [])])
    proc = subprocess.Popen(
        cmd,
        cwd=workdir,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        stdin=subprocess.DEVNULL,
        text=True,
        encoding="utf-8",
        errors="replace",
        bufsize=1,
    )
    chunks: list[str] = []

    def reader() -> None:
        assert proc.stdout is not None
        for line in proc.stdout:
            chunks.append(line)
            if on_output is not None:
                try:
                    on_output(line)
                except Exception:  # a broken callback must not kill the reader
                    pass

    t = threading.Thread(target=reader, daemon=True)
    t.start()
    deadline = None if timeout is None else time.monotonic() + timeout
    interruption: str | None = None
    while True:
        try:
            proc.wait(timeout=0.1)
            break
        except subprocess.TimeoutExpired:
            pass
        if cancel_event is not None and cancel_event.is_set():
            interruption = "cancelled"
        elif deadline is not None and time.monotonic() > deadline:
            interruption = "timeout"
        if interruption:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
            break
    t.join(timeout=10)
    return "".join(chunks), proc.returncode, interruption, cmd


def _finish_result(
    output: str, code: int | None, interruption: str | None, cmd: list[str], timeout: float | None
) -> TLCResult:
    result = parse_tool_output(output, exit_code=None if interruption else code)
    result.command = cmd
    result.exit_code = code
    if interruption == "cancelled":
        result.status = "cancelled"
        result.summary = "Cancelled by the user."
    elif interruption == "timeout":
        result.status = "timeout"
        result.summary = f"TLC timed out after {timeout:g}s."
        result.errors.append(result.summary)
    return result


def _tool_error(exc: Exception, cmd: list[str] | None = None) -> TLCResult:
    return TLCResult(status="error", summary=str(exc), errors=[str(exc)], command=cmd or [])


def run_tlc(
    spec_path: str,
    cfg_path: str | None = None,
    *,
    workers: int = 1,
    check_deadlock: bool | None = None,
    timeout: float | None = None,
    extra_args: list[str] | None = None,
    on_output: Callable[[str], None] | None = None,
    cancel_event: threading.Event | None = None,
    coverage: bool = True,
) -> TLCResult:
    """Model-check ``spec_path`` with TLC and return the parsed result.

    * ``cfg_path`` defaults to ``<Spec>.cfg`` beside the spec.
    * ``check_deadlock=False`` passes ``-deadlock`` (disables deadlock checking);
      ``None``/``True`` leave the decision to the cfg's ``CHECK_DEADLOCK``.
    * ``on_output`` is called with every output line (including its newline) as
      TLC produces it.  Setting ``cancel_event`` terminates TLC (status
      ``cancelled``); exceeding ``timeout`` seconds terminates it too (status
      ``timeout``).
    * ``coverage`` adds ``-coverage`` so action coverage is reported at the end.
    * TLC's metadata (``states/``) goes to a private temporary directory that is
      removed afterwards; nothing is written beside the spec.
    """
    spec = os.path.abspath(spec_path)
    if not os.path.isfile(spec):
        return _tool_error(FileNotFoundError(f"Spec not found: {spec_path}"))
    cfg = os.path.abspath(cfg_path) if cfg_path else _default_cfg(spec)
    workdir = tempfile.mkdtemp(prefix="tlaviz-tlc-")
    try:
        args = ["-tool", "-workers", str(int(workers)), "-metadir", os.path.join(workdir, "states"), "-cleanup"]
        args += ["-config", _cfg_arg(spec, cfg)]
        if check_deadlock is False:
            args.append("-deadlock")
        if coverage:
            args += ["-coverage", "100000"]  # interval in minutes: report only at the end
        args += list(extra_args or [])
        args.append(spec)
        try:
            output, code, interruption, cmd = _execute(
                args,
                workdir=workdir,
                timeout=timeout,
                on_output=on_output,
                cancel_event=cancel_event,
                heap=coverage_heap() if coverage or "-coverage" in (extra_args or []) else "1g",
            )
        except (ToolNotFound, OSError) as exc:
            return _tool_error(exc)
        result = _finish_result(output, code, interruption, cmd, timeout)
        if result.status == "property_violated" and result.violated is None:
            props = _cfg_names(_read_text(cfg), ("PROPERTY", "PROPERTIES"))
            # A temporal violation (2116) must be one of the checked PROPERTYs; only
            # name it when that is unambiguous.
            if len(props) == 1:
                result.violated = props[0]
                result.summary = result.summary.replace(
                    "Temporal properties were violated.", f"Temporal property {props[0]} was violated."
                )
        return result
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


def _cfg_arg(spec: str, cfg: str) -> str:
    """The ``-config`` argument for ``cfg``.

    TLC 2.19 resolves the config file name relative to the *spec's* directory
    (an absolute path outside that directory is reported as "File not found"),
    so pass the path relative to the spec directory.
    """
    try:
        return os.path.relpath(cfg, os.path.dirname(spec))
    except ValueError:  # e.g. different drives on Windows
        return cfg


def _read_text(path: str) -> str:
    try:
        return Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


# =========================================================================== cfg handling

CFG_KEYWORDS = frozenset(
    {
        "CONSTANT",
        "CONSTANTS",
        "CONSTRAINT",
        "CONSTRAINTS",
        "ACTION_CONSTRAINT",
        "ACTION_CONSTRAINTS",
        "INVARIANT",
        "INVARIANTS",
        "INIT",
        "NEXT",
        "VIEW",
        "SYMMETRY",
        "SPECIFICATION",
        "PROPERTY",
        "PROPERTIES",
        "TYPE",
        "TYPE_CONSTRAINT",
        "CHECK_DEADLOCK",
        # not accepted by TLC 2.19 but by newer versions; recognized so they are dropped
        "ALIAS",
        "POSTCONDITION",
    }
)


def _mask_comments_and_strings(text: str, *, mask_strings: bool = True) -> str:
    """Replace TLA+ comments (and optionally string contents) by spaces, keeping offsets/newlines."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == "\\" and i + 1 < n and text[i + 1] == "*":
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif c == "(" and i + 1 < n and text[i + 1] == "*":
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("(*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*)", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"' and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            if mask_strings:
                for k in range(i + 1, j - 1):
                    out[k] = " "
            i = j
        else:
            i += 1
    return "".join(out)


def _cfg_sections(text: str) -> list[tuple[str, str]]:
    """Split a cfg into ``(KEYWORD, verbatim body)`` sections, in file order."""
    masked = _mask_comments_and_strings(text)
    sections: list[tuple[str, str]] = []
    starts: list[tuple[int, int, str]] = []
    for m in re.finditer(r"[A-Za-z0-9_]+", masked):
        word = m.group()
        if word in CFG_KEYWORDS:
            prev = masked[m.start() - 1] if m.start() > 0 else " "
            if prev in " \t\r\n":
                starts.append((m.start(), m.end(), word))
    for idx, (s, e, word) in enumerate(starts):
        end = starts[idx + 1][0] if idx + 1 < len(starts) else len(text)
        sections.append((word, text[e:end]))
    return sections


def _section_words(body: str) -> list[str]:
    return re.findall(r"[A-Za-z_][A-Za-z0-9_!]*", _mask_comments_and_strings(body))


def _cfg_names(text: str, keywords: tuple[str, ...]) -> list[str]:
    out: list[str] = []
    for kw, body in _cfg_sections(text):
        if kw in keywords:
            out += _section_words(body)
    return out


_KEEP_ALWAYS = {"CONSTANT", "CONSTANTS", "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS"}
_BEHAVIOR = {"INIT", "NEXT", "SPECIFICATION"}


def _wrapper_cfg(
    sections: list[tuple[str, str]], *, keep_behavior: bool, extra: str, constants_only: bool = False
) -> str:
    parts = []
    for kw, body in sections:
        if constants_only and kw not in ("CONSTANT", "CONSTANTS"):
            continue
        if kw in _KEEP_ALWAYS or (keep_behavior and kw in _BEHAVIOR):
            parts.append(kw + body.rstrip() + "\n")
    parts.append(extra)
    return "".join(parts)


# =========================================================================== next-state relation discovery


def _module_name(spec_path: str) -> str:
    return Path(spec_path).stem


def _find_def_body(text: str, name: str) -> tuple[int, int] | None:
    """Locate ``name == body`` at module level; returns the (start, end) of the body."""
    masked = _mask_comments_and_strings(text)
    m = None
    for cand in re.finditer(rf"(?m)^[ \t]*(?:LOCAL[ \t]+)?{re.escape(name)}[ \t]*==", masked):
        if m is not None:
            return None  # ambiguous
        m = cand
    if m is None:
        return None
    start = m.end()
    end = len(text)
    boundary = re.compile(
        r"(?m)^(?:-{4,}|={4,}|(?:VARIABLES?|CONSTANTS?|ASSUME|ASSUMPTION|AXIOM|THEOREM|LEMMA|PROPOSITION|"
        r"COROLLARY|INSTANCE|RECURSIVE|USE|HIDE|LOCAL)\b|[^\s].*==)"
    )
    b = boundary.search(masked, start)
    if b:
        end = b.start()
    return start, end


def _box_action(text: str, start: int, end: int) -> tuple[str, int] | None:
    """Find the unique ``[][A]_v`` in text[start:end]; returns (verbatim A, offset of A)."""
    masked = _mask_comments_and_strings(text)
    hits = list(re.finditer(r"\[\]\s*\[", masked[start:end]))
    if len(hits) != 1:
        return None
    open_pos = start + hits[0].end() - 1
    depth = 0
    for i in range(open_pos, end):
        ch = masked[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                rest = masked[i + 1 : end].lstrip()
                if not rest.startswith("_"):
                    return None
                inner = text[open_pos + 1 : i]
                return inner, open_pos + 1
    return None


def _extends_of(text: str) -> list[str]:
    masked = _mask_comments_and_strings(text)
    m = re.search(r"\bEXTENDS\b([^\n]*(?:\n[ \t]+[^\n]*)*)", masked)
    if not m:
        return []
    names = []
    for part in m.group(1).split(","):
        w = part.strip().split()
        if w and re.fullmatch(r"[A-Za-z0-9_]+", w[0]):
            names.append(w[0])
        else:
            break
    return names


def _spec_definition_body(spec_path: str, name: str, spec_ir=None) -> tuple[str, int, int] | None:
    """Return ``(module text, body start, body end)`` for the definition ``name``.

    Tries :mod:`tlaviz.analyze` (SANY based) first to locate the verbatim body,
    then a conservative textual scan of the root module and the modules it
    EXTENDS from the same directory.
    """
    try:
        if spec_ir is None:
            from . import analyze as _an  # type: ignore[attr-defined]

            spec_ir = _an.analyze(spec_path)
        # only the root module and what it EXTENDS: names of INSTANCEd modules
        # (e.g. an abstract spec's own Spec/Next) are not visible unqualified
        closure = {spec_ir.root}
        todo = [spec_ir.root]
        while todo:
            m = todo.pop()
            for src, dst, kind in spec_ir.module_edges:
                if src == m and kind == "extends" and dst not in closure:
                    closure.add(dst)
                    todo.append(dst)
        mods = [spec_ir.modules[n] for n in [spec_ir.root, *sorted(closure - {spec_ir.root})] if n in spec_ir.modules]
        for mod in mods:
            for d in mod.definitions:
                if d.name == name and d.body_source and mod.path and not d.local:
                    text = _read_text(mod.path)
                    if text.count(d.body_source) == 1:
                        idx = text.index(d.body_source)
                        return text, idx, idx + len(d.body_source)
    except Exception:
        pass
    seen: set[str] = set()
    queue = [Path(spec_path)]
    while queue:
        p = queue.pop(0)
        if p.stem in seen or not p.is_file():
            continue
        seen.add(p.stem)
        text = _read_text(str(p))
        loc = _find_def_body(text, name)
        if loc:
            return text, loc[0], loc[1]
        queue += [p.parent / f"{m}.tla" for m in _extends_of(text)]
    return None


_NEXT_CACHE: dict[tuple, tuple[str, str]] = {}


def _locate_box(spec_path: str, name: str, spec_ir=None, _depth: int = 0) -> tuple[str, int, int, str, int] | None:
    """Find the unique ``[][A]_v`` of the specification ``name``.

    Returns ``(module text, body start, body end, A verbatim, offset of A)`` for the
    definition that literally contains it.  When ``name``'s own body has none
    (e.g. ``FairSpec == Spec /\\ Fairness``), the zero-parameter definitions it
    mentions are searched (recursively); exactly one ``[][A]_v`` must be found."""
    found = _spec_definition_body(spec_path, name, spec_ir)
    if found is None:
        return None
    text, start, end = found
    box = _box_action(text, start, end)
    if box is not None:
        return text, start, end, box[0], box[1]
    masked = _mask_comments_and_strings(text[start:end])
    if _depth >= 4 or re.search(r"\[\]\s*\[", masked):
        return None  # several boxes in this body, or too deep: ambiguous
    hits = []
    for word in dict.fromkeys(re.findall(r"(?<![!\w])([A-Za-z_][A-Za-z0-9_]*)(?!\s*\()", masked)):
        if word == name or word in ("WF_", "SF_"):
            continue
        sub = _spec_definition_body(spec_path, word, spec_ir)
        if sub is None:
            continue
        if re.search(r"\[\]\s*\[", _mask_comments_and_strings(sub[0][sub[1] : sub[2]])):
            hit = _locate_box(spec_path, word, spec_ir, _depth + 1)
            if hit is None:
                return None
            hits.append(hit)
    return hits[0] if len(hits) == 1 else None


def _next_relation(spec_path: str, sections: list[tuple[str, str]], spec_ir=None) -> tuple[str, str]:
    """Determine the next-state action for the wrapper's ``NEXT``.

    Returns ``(name, extra_definition)``: the cfg ``NEXT`` when present, otherwise
    the ``A`` of the unique ``[][A]_v`` in the ``SPECIFICATION`` formula.
    """
    for kw, body in sections:
        if kw == "NEXT":
            words = _section_words(body)
            if len(words) == 1:
                return words[0], ""
    spec_names = [w for kw, body in sections if kw == "SPECIFICATION" for w in _section_words(body)]
    if len(spec_names) != 1:
        raise TLCError("The model has neither NEXT nor a single SPECIFICATION; cannot determine the next-state action.")
    spec_dir = Path(spec_path).parent
    key = (
        spec_path,
        spec_names[0],
        tuple(sorted((p.name, p.stat().st_mtime_ns, p.stat().st_size) for p in spec_dir.glob("*.tla"))),
    )
    if key in _NEXT_CACHE:
        return _NEXT_CACHE[key]
    if _spec_definition_body(spec_path, spec_names[0], spec_ir) is None:
        raise TLCError(f"Could not find the definition of {spec_names[0]}; add NEXT to the model (.cfg).")
    located = _locate_box(spec_path, spec_names[0], spec_ir)
    if located is None:
        raise TLCError(
            f"Could not find a unique [][Next]_vars in {spec_names[0]}; add NEXT to the model (.cfg)."
        )
    text, start, end, inner, offset = located
    if re.fullmatch(r"\s*[A-Za-z_][A-Za-z0-9_]*\s*", _mask_comments_and_strings(inner)):
        answer = (_mask_comments_and_strings(inner).strip(), "")
    else:
        col = offset - (text.rfind("\n", 0, offset) + 1)
        # Keep the original column so layout-sensitive /\ and \/ lists stay aligned.
        answer = ("TLAVIZ_Next", "TLAVIZ_Next ==\n" + " " * max(col, 1) + inner.rstrip() + "\n")
    _NEXT_CACHE[key] = answer
    return answer


# =========================================================================== precise action labels

_FLAT_CACHE: dict[tuple, "_Flat | None"] = {}


class _Flat:
    """A flattened next-state relation for the wrapper (see :mod:`tlaviz.tlc_flatten`)."""

    def __init__(
        self,
        defs: str,
        labels: dict[str, str],
        acts: list[str],
        init_section: str | None,
        spec_parts: tuple[str, str, int] | None,
    ):
        self.defs = defs  # helper, TLAVIZ_Act_i and TLAVIZ_FlatNext definitions
        self.labels = labels  # wrapper operator name -> display label
        self.acts = acts  # TLAVIZ_Act_i names, in order
        self.init_section = init_section  # verbatim "INIT ..." cfg section (INIT/NEXT models)
        self.spec_parts = spec_parts  # (text before A, text after A, column) of [][A]_v in SPECIFICATION
        self.graph_defs, self.graph_cfg = self.behavior(FLAT_NEXT)
        # Same relation, but every step also sets TLAVIZ_args' to the record of
        # its bindings (see tlc_flatten.flatten_next(args=True)); None if unavailable.
        self.args_defs: str | None = None

    def behavior(self, next_name: str, extra_init: str | None = None) -> tuple[str, str]:
        """(definitions, cfg lines) for a behavior using ``next_name`` as next-state
        relation, the model's initial predicate and optionally the state predicate
        operator ``extra_init`` conjoined to it."""
        if self.init_section is not None:
            if extra_init is None:
                return "", f"{self.init_section}\nNEXT {next_name}\n"
            names = _section_words(self.init_section[len("INIT"):])
            defs = "TLAVIZ_InitX == " + " /\\ ".join([*names, extra_init]) + "\n"
            return defs, f"INIT TLAVIZ_InitX\nNEXT {next_name}\n"
        assert self.spec_parts is not None
        pre, post, col0 = self.spec_parts
        name = "TLAVIZ_FlatSpec" if next_name == FLAT_NEXT else f"TLAVIZ_Spec_{next_name}"
        defs = f"{name} ==\n" + " " * col0 + (pre + " " + next_name + " " + post).rstrip() + "\n"
        if extra_init is not None:
            defs += f"{name}X == {extra_init} /\\ {name}\n"
            name += "X"
        return defs, f"SPECIFICATION {name}\n"

    def relabel(self, edges: list[GraphEdge]) -> list[GraphEdge]:
        out: list[GraphEdge] = []
        seen: set[tuple[str, str, str | None]] = set()
        for e in edges:
            action = self.labels.get(e.action, e.action) if e.action is not None else None
            key = (e.source, e.target, action)
            if key not in seen:
                seen.add(key)
                out.append(GraphEdge(source=e.source, target=e.target, action=action))
        return out


def _dir_signature(spec: str) -> tuple:
    return tuple(sorted((p.name, p.stat().st_mtime_ns, p.stat().st_size) for p in Path(spec).parent.glob("*.tla")))


def _flat_behavior(spec: str, cfg: str, sections: list[tuple[str, str]]) -> _Flat | None:
    """Flattened next-state relation for precise labels, or ``None`` (use TLC's labels)."""
    key = (spec, cfg, _read_text(cfg), _dir_signature(spec))
    if key in _FLAT_CACHE:
        return _FLAT_CACHE[key]
    flat: _Flat | None = None
    try:
        flat = _compute_flat(spec, cfg, sections)
    except Exception:  # any doubt: keep TLC's own labels
        flat = None
    _FLAT_CACHE[key] = flat
    return flat


def _compute_flat(spec: str, cfg: str, sections: list[tuple[str, str]]) -> _Flat | None:
    from . import analyze as _an
    from .tlc_flatten import FLAT_NEXT, flatten_next

    spec_ir = _an.analyze(spec, cfg)
    next_name, next_def = _next_relation(spec, sections, spec_ir)
    if spec_ir.next_tree is None:
        return None
    if next_def:
        inner = next_def.split("\n", 1)[1].strip()
        if spec_ir.next_tree.text.strip() != inner:
            return None
        flat = flatten_next(spec_ir, None, "Next")
    else:
        flat = flatten_next(spec_ir, next_name, next_name)
    args_defs = None
    try:
        fa = flatten_next(spec_ir, None if next_def else next_name, "Next" if next_def else next_name, args=True)
        if fa.labels == flat.labels and fa.acts == flat.acts:
            args_defs = fa.defs
    except Exception:
        args_defs = None
    kws = {kw for kw, _ in sections}
    if "INIT" in kws and "NEXT" in kws:
        inits = [kw + body.rstrip() for kw, body in sections if kw == "INIT"]
        if len(inits) != 1:
            return None
        out = _Flat(flat.defs, flat.labels, flat.acts, inits[0], None)
        out.args_defs = args_defs
        return out
    else:
        spec_names = [w for kw, body in sections if kw == "SPECIFICATION" for w in _section_words(body)]
        if len(spec_names) != 1:
            return None
        located = _locate_box(spec, spec_names[0], spec_ir)
        if located is None:
            return None
        # (for FairSpec == Spec /\ Fairness this is Spec's body: the fairness part
        # does not matter for which states and steps exist)
        text, start, end, inner, offset = located
        col0 = start - (text.rfind("\n", 0, start) + 1)
        parts = (text[start:offset], text[offset + len(inner) : end], col0)
        out = _Flat(flat.defs, flat.labels, flat.acts, None, parts)
        out.args_defs = args_defs
        return out


# =========================================================================== DOT parsing

_DOT_NODE_RE = re.compile(r'^(-?\d+) \[label="((?:[^"\\]|\\.)*)"(.*)\]\s*;?\s*$')
_DOT_EDGE_RE = re.compile(r'^(-?\d+) -> (-?\d+)(?: \[label="((?:[^"\\]|\\.)*)"(.*)\])?\s*;?\s*$')


def _dot_unescape(s: str) -> str:
    out: list[str] = []
    i = 0
    while i < len(s):
        c = s[i]
        if c == "\\" and i + 1 < len(s):
            nxt = s[i + 1]
            out.append("\n" if nxt == "n" else nxt)
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def state_id(values: dict[str, dict]) -> str:
    """Stable id of a state: a hash of its canonical tagged values.

    Equal states get the same id in any run.  TLC's own fingerprints cannot be
    used across runs, and neither can its printed text: TLC orders state
    variables, record fields and set elements by an internal symbol-table order
    that changes when the root module changes (e.g. with the wrapper modules used
    for exploration).  :func:`tlaviz.tlc_values.canonical_state` removes that
    order dependence.
    """
    canon = json.dumps(canonical_state(values), sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return "s" + hashlib.sha256(canon.encode("utf-8")).hexdigest()[:16]


def parse_dot(text: str) -> tuple[list[GraphNode], list[GraphEdge], bool]:
    """Parse a TLC ``-dump dot,actionlabels`` file.

    Returns ``(nodes, edges, closed)``; ``closed`` is False when the file is
    truncated (TLC did not finish writing it).  Node ids come from
    :func:`state_id` (``"fp<fingerprint>"`` if a label cannot be parsed as a
    state); initial states are the ones TLC draws with ``style = filled``.
    Identical duplicate edges (same source, target and action) are reported once.
    """
    nodes: list[GraphNode] = []
    edges: list[GraphEdge] = []
    ids: dict[str, str] = {}  # TLC fingerprint -> node id
    used: set[str] = set()
    pending: list[tuple[str, str, str | None]] = []
    seen_edges: set[tuple[str, str, str | None]] = set()
    closed = text.rstrip().endswith("}") and text.rstrip()[:-1].rstrip().endswith("}")
    for line in text.split("\n"):
        if not line or line[0] not in "-0123456789":
            continue
        m = _DOT_EDGE_RE.match(line)
        if m:
            action = _dot_unescape(m.group(3)) if m.group(3) is not None else None
            pending.append((m.group(1), m.group(2), action))
            continue
        m = _DOT_NODE_RE.match(line)
        if m and m.group(1) not in ids:
            label = _dot_unescape(m.group(2))
            values = parse_state(label)
            node_id = state_id(values) if values is not None else f"fp{m.group(1)}"
            if node_id in used:  # TLC distinguishes states we cannot: keep them apart
                node_id = f"{node_id}-fp{m.group(1)}"
            used.add(node_id)
            ids[m.group(1)] = node_id
            nodes.append(
                GraphNode(
                    id=node_id,
                    values=values if values is not None else {},
                    label=label,
                    initial="style = filled" in m.group(3),
                )
            )
    for src, dst, action in pending:
        if src in ids and dst in ids:
            key = (ids[src], ids[dst], action)
            if key not in seen_edges:
                seen_edges.add(key)
                edges.append(GraphEdge(source=key[0], target=key[1], action=action))
    return nodes, edges, closed


# =========================================================================== wrapper runs


def _require_cfg(spec_path: str, cfg_path: str | None) -> tuple[str, str]:
    spec = os.path.abspath(spec_path)
    if not os.path.isfile(spec):
        raise TLCError(f"Spec not found: {spec_path}")
    cfg = os.path.abspath(cfg_path) if cfg_path else _default_cfg(spec)
    if not os.path.isfile(cfg):
        raise TLCError(f"Model configuration not found: {cfg}")
    return spec, cfg


def _run_wrapper(
    spec: str,
    module_body: str,
    cfg_text: str,
    *,
    extends: tuple[str, ...] = (),
    timeout: float | None,
    dump: bool = True,
    workers: int = 1,
    extra_args: list[str] | None = None,
    cancel_event: threading.Event | None = None,
    on_output: Callable[[str], None] | None = None,
    extra_modules: dict[str, str] | None = None,
    lib_dirs: list[str] | None = None,
) -> tuple[TLCResult, str]:
    """Run TLC on a generated wrapper module (EXTENDS the spec) and return (result, dot text).

    The wrapper and all TLC metadata live in a private temporary directory; the
    spec's directory (plus ``lib_dirs``) is only put on SANY's library path.
    ``extra_modules`` (module name -> full module text) are written next to the
    wrapper."""
    workdir = tempfile.mkdtemp(prefix="tlaviz-explore-")
    try:
        for name, text in (extra_modules or {}).items():
            Path(workdir, name + ".tla").write_text(text, encoding="utf-8")
        lines = [f"---- MODULE {WRAPPER_MODULE} ----", "EXTENDS " + ", ".join([_module_name(spec), *extends])]
        lines.append("TLAVIZ_TLC == INSTANCE TLC")
        lines.append(module_body.rstrip())
        lines.append("====")
        tla = os.path.join(workdir, WRAPPER_MODULE + ".tla")
        cfg = os.path.join(workdir, WRAPPER_MODULE + ".cfg")
        Path(tla).write_text("\n".join(lines) + "\n", encoding="utf-8")
        Path(cfg).write_text(cfg_text, encoding="utf-8")
        dot_base = os.path.join(workdir, "graph")
        args = [
            "-tool",
            "-workers",
            str(int(workers)),
            "-deadlock",
            "-fp",
            "0",  # fixed fingerprint polynomial: deterministic runs
            "-metadir",
            os.path.join(workdir, "states"),
            "-cleanup",
        ]
        if dump:
            args += ["-dump", "dot,actionlabels", dot_base]
        args += [*(extra_args or []), "-config", _cfg_arg(tla, cfg), tla]
        try:
            output, code, interruption, cmd = _execute(
                args,
                workdir=workdir,
                timeout=timeout,
                jvm_args=[
                    "-DTLA-Library="
                    + os.pathsep.join(dict.fromkeys([os.path.dirname(spec), *(lib_dirs or [])]))
                ],
                cancel_event=cancel_event,
                on_output=on_output,
                heap=coverage_heap() if "-coverage" in (extra_args or []) else "1g",
            )
        except (ToolNotFound, OSError) as exc:
            raise TLCError(str(exc)) from exc
        result = _finish_result(output, code, interruption, cmd, timeout)
        dot = _read_text(dot_base + ".dot") if dump else ""
        return result, dot
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


def state_graph(
    spec_path: str,
    cfg_path: str | None = None,
    *,
    max_states: int = 2000,
    timeout: float | None = 120,
    precise_labels: bool = True,
) -> StateGraph:
    """Explore the reachable state graph with TLC (``-dump dot,actionlabels``).

    Semantics:

    * The model's CONSTANTS (incl. ``<-`` overrides and model values), INIT/NEXT
      or SPECIFICATION, CONSTRAINT and ACTION_CONSTRAINT are kept.  INVARIANTs,
      PROPERTYs, SYMMETRY and VIEW are dropped and deadlock checking is off, so
      the graph is the full reachable graph (TLC stops writing the graph at the
      first violation otherwise; SYMMETRY/VIEW would merge distinct states).
      Run :func:`run_tlc` for the actual check.
    * ``max_states`` is enforced with an extra state constraint
      ``TLCGet("distinct") <= max_states``.  States rejected by a constraint are
      dropped by TLC entirely, so a rejection is only possible once TLC holds
      more than ``max_states`` distinct states; the graph is reported complete
      only if TLC finished without error with at most ``max_states`` states.
      Otherwise ``complete`` is False and the graph keeps the first
      ``max_states`` discovered states (BFS order).
    * ``result`` is the exploration run's :class:`TLCResult`.
    * With ``precise_labels`` the next-state relation is flattened (see
      :mod:`tlaviz.tlc_flatten`) so edges carry the real action names (e.g.
      ``ReceiveConfig`` instead of ``Next``); if that is not possible, or the
      flattened run fails, TLC's own labels are used.
    """
    if max_states < 1:
        raise ValueError("max_states must be >= 1")
    spec, cfg = _require_cfg(spec_path, cfg_path)
    sections = _cfg_sections(_read_text(cfg))
    flat = _flat_behavior(spec, cfg, sections) if precise_labels else None
    if flat is not None:
        graph = _state_graph_run(spec, sections, max_states, timeout, flat)
        if graph.result is not None and graph.result.status in ("ok", "cancelled", "timeout"):
            return graph
    return _state_graph_run(spec, sections, max_states, timeout, None)


def _state_graph_run(
    spec: str, sections: list[tuple[str, str]], max_states: int, timeout: float | None, flat: _Flat | None
) -> StateGraph:
    body = f'TLAVIZ_Limit == TLAVIZ_TLC!TLCGet("distinct") <= {int(max_states)}\n'
    if flat is None:
        cfg_text = _wrapper_cfg(sections, keep_behavior=True, extra="CONSTRAINT TLAVIZ_Limit\n")
    else:
        body += flat.defs + flat.graph_defs
        cfg_text = _wrapper_cfg(sections, keep_behavior=False, extra=flat.graph_cfg + "CONSTRAINT TLAVIZ_Limit\n")
    result, dot = _run_wrapper(spec, body, cfg_text, timeout=timeout)
    nodes, edges, closed = parse_dot(dot)
    if flat is not None:
        edges = flat.relabel(edges)
    distinct = result.stats.distinct
    complete = (
        result.status == "ok"
        and closed
        and distinct is not None
        and distinct <= max_states
        and distinct == len(nodes)
    )
    if len(nodes) > max_states:
        keep = {n.id for n in nodes[:max_states]}
        nodes = nodes[:max_states]
        edges = [e for e in edges if e.source in keep and e.target in keep]
    if not complete and result.status == "ok":
        result.summary = f"State graph truncated at {max_states} states (exploration incomplete)."
    return StateGraph(nodes=nodes, edges=edges, complete=complete, result=result)


def initial_states(spec_path: str, cfg_path: str | None = None, *, timeout: float | None = 60) -> list[GraphNode]:
    """All initial states of the model (CONSTRAINTs applied, like TLC does).

    Uses an ``ACTION_CONSTRAINT`` that rejects every transition, so no
    successor state is ever stored.  Raises :class:`TLCError` on failure.
    """
    spec, cfg = _require_cfg(spec_path, cfg_path)
    sections = _cfg_sections(_read_text(cfg))
    body = 'TLAVIZ_NoStep == TLAVIZ_TLC!TLCGet("level") < 1\n'
    cfg_text = _wrapper_cfg(sections, keep_behavior=True, extra="ACTION_CONSTRAINT TLAVIZ_NoStep\n")
    result, dot = _run_wrapper(spec, body, cfg_text, timeout=timeout)
    nodes, _, closed = parse_dot(dot)
    m = re.search(r"Finished computing initial states: (\d+) distinct state", result.output)
    expected = int(m.group(1)) if m else None
    if result.status == "ok" and closed and expected == len(nodes):
        return nodes
    # An error raised while evaluating the next-state action on the initial
    # states happens after all of them were computed and written.
    if expected is not None and len(nodes) == expected and result.status not in ("cancelled", "timeout") and closed:
        return nodes
    raise TLCError(f"Could not compute the initial states: {result.summary}", result)


def _state_definitions(values: dict[str, dict]) -> tuple[str, str, tuple[str, ...]]:
    """Wrapper text fixing the state ``values``: (definitions incl. ``TLAVIZ_Start``,
    cfg lines declaring the model-value constants, extra EXTENDS)."""
    if not values:
        raise TLCError("No state given.")
    for var, val in values.items():
        try:
            validate_value(val, var)
        except ValueError as exc:
            raise TLCError(f"Invalid state value: {exc}") from exc
    mv_names = sorted(set().union(*(model_values_in(v) for v in values.values())))
    mv_map = {name: f"TLAVIZ_MV_{name}" for name in mv_names}
    conj = []
    for var in sorted(values):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", var):
            raise TLCError(f"Invalid variable name: {var!r}")
        conj.append(f"  /\\ {var} = {format_value_portable(values[var], mv_map)}")
    extends = ("Integers",) if any(contains_negative(v) for v in values.values()) else ()  # prefix minus
    body = ""
    if mv_map:
        body += "CONSTANTS " + ", ".join(mv_map.values()) + "\n"
    body += "TLAVIZ_Start ==\n" + "\n".join(conj) + "\n"
    cfg = ""
    if mv_map:
        cfg = "CONSTANTS\n" + "".join(f"  {c} = {name}\n" for name, c in mv_map.items())
    return body, cfg, extends


def successors(
    spec_path: str,
    cfg_path: str | None,
    values: dict[str, dict],
    *,
    timeout: float | None = 60,
    precise_labels: bool = True,
    with_args: bool = True,
) -> list[Successor]:
    """Direct successors of the state ``values`` (variable -> tagged value).

    A wrapper module whose ``Init`` fixes every variable to the given value and
    whose ``NEXT`` is the model's next-state action is checked with
    ``ACTION_CONSTRAINT TLCGet("level") < 2`` (transitions are only allowed out
    of the given state), plus the model's own CONSTANTS/CONSTRAINT/
    ACTION_CONSTRAINT.  Model values are referenced through fresh constants
    assigned the same model values in the cfg (TLC model values are identified
    by name).  Returns :class:`Successor` items - ``(action, state)`` pairs in
    TLC's order with the step's bindings in ``.args``.  Node ids are
    :func:`state_id` values, equal to the ids used by :func:`state_graph`/
    :func:`initial_states`; labels are TLC's verbatim text from this run (TLC
    may order the variables differently than in another run).

    ``precise_labels`` works as in :func:`state_graph`.  With ``with_args`` each
    step also reports the values bound for it (action parameters named as in the
    action's definition, plus enclosing ``\\E``-bound names not passed on): the
    flattened relation sets an extra variable ``TLAVIZ_args``, stripped from the
    returned states.  Two choices leading to the same state are then separate
    entries (they differ in ``.args``); the set of successor *states* is
    unchanged.  Falls back to entries without ``.args`` (None) when bindings are
    not available.
    """
    spec, cfg = _require_cfg(spec_path, cfg_path)
    if not values:
        raise TLCError("No state given.")
    sections = _cfg_sections(_read_text(cfg))
    flat = _flat_behavior(spec, cfg, sections) if precise_labels else None
    if flat is not None:
        for args in ((True, False) if with_args and flat.args_defs else (False,)):
            try:
                return _successors_run(spec, sections, values, timeout, flat, with_args=args)
            except TLCError as exc:
                if exc.result is not None and exc.result.status in ("cancelled", "timeout"):
                    raise
    return _successors_run(spec, sections, values, timeout, None)


class Successor(tuple):
    """``(action, node)`` pair (unpacks like the 2-tuples returned before) with the
    step's bindings in ``.args`` (``{name: value}`` in the spec's order; ``{}``
    when the step binds nothing; ``None`` when unknown)."""

    def __new__(cls, action: str | None, node: GraphNode, args: dict | None = None):
        obj = super().__new__(cls, (action, node))
        obj.args = args
        return obj

    @property
    def action(self) -> str | None:
        return self[0]

    @property
    def node(self) -> GraphNode:
        return self[1]


ARGS_VAR = "TLAVIZ_args"


def args_dict(value: dict | None) -> dict | None:
    """The tagged ``TLAVIZ_args`` value as an ordered ``{name: value}`` dict."""
    if value is None:
        return None
    if value.get("t") == "record":
        return {k: v for k, v in value["v"]}
    if value.get("t") in ("seq", "fn") and not value.get("v"):
        return {}
    if value.get("t") == "fn" and all(k.get("t") == "str" for k, _ in value["v"]):
        return {k["v"]: v for k, v in value["v"]}
    return None


def _strip_label_var(label: str, var: str) -> str:
    out: list[str] = []
    skipping = False
    for line in label.split("\n"):
        if line.startswith("/\\ "):
            skipping = line.startswith(f"/\\ {var} = ")
        if not skipping:
            out.append(line)
    return "\n".join(out)


def _strip_args_nodes(nodes: list[GraphNode], edges: list[GraphEdge]) -> tuple[list[GraphNode], list[GraphEdge], dict]:
    """Remove TLAVIZ_args from the states; node ids become those of the projected
    states.  Returns (nodes, edges with .args set from the target, old id -> args)."""
    remap: dict[str, str] = {}
    argmap: dict[str, dict | None] = {}
    out_nodes: list[GraphNode] = []
    for n in nodes:
        vals = dict(n.values)
        a = vals.pop(ARGS_VAR, None)
        nid = state_id(vals)
        remap[n.id] = nid
        argmap[n.id] = args_dict(a)
        out_nodes.append(GraphNode(id=nid, values=vals, label=_strip_label_var(n.label, ARGS_VAR), initial=n.initial))
    out_edges = [
        GraphEdge(source=remap[e.source], target=remap[e.target], action=e.action, args=argmap.get(e.target))
        for e in edges
        if e.source in remap and e.target in remap
    ]
    return out_nodes, out_edges, argmap


def _successors_run(
    spec: str,
    sections: list[tuple[str, str]],
    values: dict[str, dict],
    timeout: float | None,
    flat: _Flat | None,
    with_args: bool = False,
) -> list[Successor]:
    with_args = bool(with_args and flat is not None and flat.args_defs)
    if flat is None:
        next_name, next_def = _next_relation(spec, sections)
    else:
        next_name, next_def = FLAT_NEXT, (flat.args_defs if with_args else flat.defs)

    state_defs, extra, extends = _state_definitions(values)
    body = (f"VARIABLE {ARGS_VAR}\n" if with_args else "") + state_defs + next_def
    init = "TLAVIZ_Start"
    if with_args:
        body += f"TLAVIZ_StartA == TLAVIZ_Start /\\ {ARGS_VAR} = <<>>\n"
        init = "TLAVIZ_StartA"
    body += 'TLAVIZ_OneStep == TLAVIZ_TLC!TLCGet("level") < 2\n'
    extra += f"INIT {init}\nNEXT {next_name}\nACTION_CONSTRAINT TLAVIZ_OneStep\n"
    cfg_text = _wrapper_cfg(sections, keep_behavior=False, extra=extra)
    result, dot = _run_wrapper(spec, body, cfg_text, extends=extends, timeout=timeout)
    nodes, edges, closed = parse_dot(dot)
    if flat is not None:
        edges = flat.relabel(edges)
    if with_args:
        for st in result.trace:
            st.values.pop(ARGS_VAR, None)
        # keep one entry per distinct (action, state, bindings): ids change after stripping
        raw_nodes = nodes
        nodes, edges, _ = _strip_args_nodes(nodes, edges)
        del raw_nodes
    starts = [n for n in nodes if n.initial]
    ok = result.status == "ok" and closed
    if not ok and len(starts) == 1 and closed and result.status == "error":
        # TLC explores breadth-first with one worker, so an error raised while
        # expanding a *successor* s (error trace = start, s, ...) happens after every
        # transition out of the start state was generated and written.  An error
        # while expanding the start itself prints only the start, or the start and
        # an incompletely specified state (which is never a node of the graph).
        succ_values = [canonical_state(by.values) for by in nodes if not by.initial]
        tr = result.trace
        ok = (
            len(tr) >= 2
            and canonical_state(tr[0].values) == canonical_state(starts[0].values)
            and tr[1].kind == "state"
            and canonical_state(tr[1].values) in succ_values
            and not any(_has_raw(v) for v in tr[1].values.values())
        )
    if not ok or len(starts) != 1:
        if ok and not starts:
            raise TLCError("The given state is excluded by the model's CONSTRAINT (or is not a valid state).", result)
        raise TLCError(f"Could not compute successors: {result.summary}", result)
    start = starts[0]
    by_id = {n.id: n for n in nodes}
    out: list[Successor] = []
    seen: set[tuple] = set()
    for e in edges:
        if e.source == start.id and e.target in by_id:
            n = by_id[e.target]
            a = e.args if with_args else None
            key = (e.action, n.id, repr(a))
            if key in seen:
                continue
            seen.add(key)
            out.append(Successor(e.action, GraphNode(id=n.id, values=n.values, label=n.label, initial=False), a))
    return out


# =========================================================================== PlusCal


_PCAL_LOC_RE = re.compile(r"line (\d+), column (\d+)")


def translate_pluscal(spec_path: str) -> tuple[bool, str, list[Diagnostic]]:
    """Run the PlusCal translator (``pcal.trans -nocfg``) on ``spec_path`` in place.

    The translator rewrites the ``.tla`` file and writes a ``<Spec>.old`` backup;
    the backup is removed afterwards (a pre-existing ``.old`` file is restored
    byte-for-byte).  ``-nocfg`` keeps the user's ``.cfg`` untouched.
    Returns ``(ok, output, diagnostics)``.
    """
    spec = os.path.abspath(spec_path)
    if not os.path.isfile(spec):
        return False, f"Spec not found: {spec_path}", [
            Diagnostic(severity="error", message=f"Spec not found: {spec_path}", file=spec_path, source="pcal")
        ]
    old = str(Path(spec).with_suffix(".old"))
    previous_old = Path(old).read_bytes() if os.path.isfile(old) else None
    workdir = tempfile.mkdtemp(prefix="tlaviz-pcal-")
    try:
        try:
            output, code, interruption, _cmd = _execute(
                ["-nocfg", spec], workdir=workdir, timeout=120, main_class="pcal.trans"
            )
        except (ToolNotFound, OSError) as exc:
            return False, str(exc), [Diagnostic(severity="error", message=str(exc), file=spec_path, source="pcal")]
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
        if previous_old is not None:
            Path(old).write_bytes(previous_old)
        elif os.path.isfile(old):
            os.remove(old)
    ok = code == 0 and interruption is None and "Translation completed." in output
    diagnostics: list[Diagnostic] = []
    if not ok:
        diagnostics.append(_pcal_diagnostic(output, spec_path, interruption))
    for line in output.splitlines():
        if line.lower().startswith("warning"):
            diagnostics.append(Diagnostic(severity="warning", message=line.strip(), file=spec_path, source="pcal"))
    return ok, output, diagnostics


def _pcal_diagnostic(output: str, spec_path: str, interruption: str | None) -> Diagnostic:
    if interruption:
        return Diagnostic(severity="error", message=f"PlusCal translator {interruption}", file=spec_path, source="pcal")
    m = re.search(r"Unrecoverable error:\s*\n(.*)", output, re.DOTALL)
    text = m.group(1) if m else output
    lines = [ln.strip() for ln in text.strip().splitlines() if ln.strip()]
    msg_lines = [ln[3:].strip() if ln.startswith("-- ") else ln for ln in lines if not _PCAL_LOC_RE.fullmatch(ln.rstrip("."))]
    message = " ".join(msg_lines) if msg_lines else "PlusCal translation failed."
    loc = _PCAL_LOC_RE.search(text)
    return Diagnostic(
        severity="error",
        message=message,
        file=spec_path,
        line=int(loc.group(1)) if loc else None,
        col=int(loc.group(2)) if loc else None,
        source="pcal",
    )


def tla2tools_available() -> bool:
    try:
        find_tla2tools()
        from .tools import find_java

        find_java()
        return True
    except ToolNotFound:
        return False
