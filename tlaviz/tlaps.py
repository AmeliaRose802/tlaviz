"""Run the TLA+ proof manager (tlapm / TLAPS) and interpret its results.

``tlapm --toolbox 0 0 --strict`` prints one framed message per obligation and
status change::

    @!!BEGIN
    @!!type:obligation
    @!!id:14
    @!!loc:16:5:16:7          (line:col:line:col in the checked module)
    @!!status:failed          (to be proved | being proved | proved | failed | trivial ...)
    @!!prover:smt
    @!!reason:timeout
    @!!obl:<the obligation, verbatim>
    @!!END

and, with ``--strict``, plain lines for proof steps that are not proved at all::

    Omitted proof at File "./M.tla", line 18, characters 11-17
    Missing proof at File "./M.tla", line 3, character 33     (THEOREM without proof:
                                                               tlapm silently ASSUMES it)
    [ERROR]: Proof incomplete in module "M": 1 missing, 2 omitted proof step(s).
    [INFO]: All 29 obligations proved.  |  [ERROR]: 2/18 obligations failed.

(all verified against tlapm 290e5f0).  A proof counts as **proved only** if
tlapm exited normally (exit code 0), no obligation failed, nothing is omitted
or missing, and tlapm printed "All N obligations proved.".

tlapm's fingerprint cache is kept under ``~/.cache/tlaviz/tlapm/<hash>`` (never
next to the user's files); the process runs in a private temporary directory.
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable
from pathlib import Path

from .ir import Loc
from .review_types import ProofObligation, ProofReport, ProofStep, TheoremSummary

__all__ = ["find_tlapm", "run_tlapm", "parse_tlapm_output", "apply_obligations", "TlapmNotFound"]

_INTERIM = {"to be proved", "being proved"}


class TlapmNotFound(RuntimeError):
    pass


def find_tlapm() -> str:
    """Locate tlapm: ``$TLAVIZ_TLAPM``, then ``tlapm`` on PATH, then ``~/.local/bin/tlapm``."""
    env = os.environ.get("TLAVIZ_TLAPM")
    if env:
        if os.access(env, os.X_OK):
            return env
        raise TlapmNotFound(f"TLAVIZ_TLAPM points to a missing program: {env}")
    found = shutil.which("tlapm")
    if found:
        return found
    default = Path.home() / ".local" / "bin" / "tlapm"
    if default.is_file() and os.access(default, os.X_OK):
        return str(default)
    raise TlapmNotFound("tlapm (the TLA+ proof manager) is not installed.")


def tlapm_available() -> bool:
    try:
        find_tlapm()
        return True
    except TlapmNotFound:
        return False


def _cache_dir(proof_path: str) -> str:
    key = hashlib.sha256(os.path.abspath(proof_path).encode()).hexdigest()[:16]
    d = Path.home() / ".cache" / "tlaviz" / "tlapm" / key
    d.mkdir(parents=True, exist_ok=True)
    return str(d)


# ---------------------------------------------------------------------------- parsing

_BLOCK_RE = re.compile(r"@!!BEGIN\n(.*?)@!!END", re.DOTALL)
_FIELD_RE = re.compile(r"^@!!(\w+):(.*)$", re.MULTILINE)
_UNPROVED_RE = re.compile(
    r'^(Omitted|Missing) proof at File "(.*?)", line (\d+), characters? (\d+)(?:-(\d+))?', re.MULTILINE
)
_SUMMARY_RE = re.compile(r"^\[(INFO|ERROR)\]: (.*obligations?.*)$", re.MULTILINE)
_ALL_PROVED_RE = re.compile(r"^All (\d+) obligations? proved\.$")


def _loc(text: str | None, module: str) -> Loc | None:
    if not text:
        return None
    m = re.fullmatch(r"(\d+):(\d+):(\d+):(\d+)", text.strip())
    if not m:
        return None
    l1, c1, l2, c2 = map(int, m.groups())
    return Loc(file=module, line=l1, col=c1, end_line=l2, end_col=c2)


def parse_tlapm_output(text: str, module: str, exit_code: int | None = None) -> ProofReport:
    """Parse ``tlapm --toolbox 0 0 --strict`` output (pure)."""
    report = ProofReport(module=module, path=None, tlapm_ran=True, tlapm_output=text, tlapm_exit_code=exit_code)
    m = re.search(r"^\\\* TLAPM version (\S+)", text, re.MULTILINE)
    report.tlapm_version = m.group(1) if m else None
    per_id: dict[int, list[dict[str, str]]] = {}
    for b in _BLOCK_RE.findall(text):
        fields: dict[str, str] = {}
        obl = None
        if "\n@!!obl:" in "\n" + b:
            head, _, obl = b.partition("@!!obl:")
            b = head
        for k, v in _FIELD_RE.findall(b):
            fields[k] = v.strip()
        if obl is not None:
            fields["obl"] = obl.strip("\n")
        if fields.get("type") == "obligation" and fields.get("id", "").isdigit():
            per_id.setdefault(int(fields["id"]), []).append(fields)
    for oid in sorted(per_id):
        msgs = per_id[oid]
        last = msgs[-1]
        status = last.get("status", "unknown")
        if status in _INTERIM:
            status = "unknown"  # never finished (e.g. tlapm was stopped)
        message = ""
        if status != "proved":
            fails = [f"{x.get('prover', '?')}: {x.get('reason', x.get('status', ''))}" for x in msgs if x.get("status") == "failed"]
            obl = next((x["obl"] for x in reversed(msgs) if "obl" in x), "")
            message = "\n".join([*fails, obl]).strip()
        prover = last.get("prover")
        report.obligations.append(
            ProofObligation(id=oid, loc=_loc(last.get("loc") or msgs[0].get("loc"), module), status=status, prover=prover, message=message)
        )
    for k, m2 in enumerate(_UNPROVED_RE.finditer(text), 1):
        kind, path, line, c1, c2 = m2.groups()
        line_i, c1_i = int(line), int(c1)
        report.obligations.append(
            ProofObligation(
                id=-k,  # not a tlapm obligation: a proof step tlapm did not check at all
                loc=Loc(file=Path(path).stem, line=line_i, col=c1_i, end_line=line_i, end_col=int(c2) if c2 else c1_i),
                status=kind.lower(),  # "omitted" | "missing"
                prover=None,
                message=m2.group(0),
            )
        )
    summaries = _SUMMARY_RE.findall(text)
    report.tlapm_summary = summaries[-1][1].strip() if summaries else ""
    report.tlapm_status = _overall_status(report, text, exit_code)
    return report


def _overall_status(report: ProofReport, text: str, exit_code: int | None) -> str:
    statuses = [o.status for o in report.obligations]
    if "Could not parse" in text or "ending abnormally" in text:
        return "error"
    if "failed" in statuses or re.search(r"obligations? failed", report.tlapm_summary):
        return "failed"
    if "omitted" in statuses or "missing" in statuses or "Proof incomplete" in text:
        return "incomplete"
    m = _ALL_PROVED_RE.match(report.tlapm_summary)
    if (
        exit_code == 0
        and m
        and all(s in ("proved", "trivial") for s in statuses)
        and int(m.group(1)) == len([s for s in statuses if s in ("proved", "trivial")])
    ):
        return "proved"
    return "error"


# ---------------------------------------------------------------------------- step aggregation


def _within(o: Loc, s: Loc) -> bool:
    return (s.line, s.col) <= (o.line, o.col) and (o.end_line, o.end_col) <= (s.end_line, s.end_col)


def _aggregate(statuses: list[str]) -> str | None:
    if not statuses:
        return None
    if "failed" in statuses:
        return "failed"
    if "unknown" in statuses:
        return "unknown"
    unproved = any(s in ("omitted", "missing") for s in statuses)
    proved = any(s in ("proved", "trivial") for s in statuses)
    if unproved:
        return "partial" if proved else "omitted"
    return "proved"


def apply_obligations(report: ProofReport) -> None:
    """Attach obligation results to the static theorem/step outline (in place):
    sets ``ProofStep.status``, ``TheoremSummary.status`` and ``ProofObligation.step``.
    Obligations are matched by location (the obligation's span lies inside the
    step's span; the innermost step wins)."""
    obls = [o for o in report.obligations if o.loc is not None and o.loc.file == report.module]

    def visit(step: ProofStep, owner: str | None) -> list[str]:
        here: list[str] = []
        owner = step.label or owner  # leaf BY/OBVIOUS proofs belong to the enclosing labelled step
        for ch in step.children:
            here += visit(ch, owner)
        if step.loc is not None:
            for o in obls:
                if _within(o.loc, step.loc) and o.step is None and not any(
                    c.loc is not None and _within(o.loc, c.loc) for c in step.children
                ):
                    o.step = owner
                    here.append(o.status)
            mine = [o.status for o in obls if _within(o.loc, step.loc)]
        else:
            mine = here
        step.status = _aggregate(mine) if report.tlapm_ran else None
        return mine

    for th in report.theorems:
        if th.proof is not None:
            visit(th.proof, th.name)
        if not report.tlapm_ran:
            th.status = "not_run"
            continue
        inside = [o for o in obls if th.loc is not None and _within(o.loc, th.loc)]
        for o in inside:
            if o.step is None:
                o.step = th.name
        st = _aggregate([o.status for o in inside])
        if st is None:
            st = "omitted" if (not th.has_proof or th.omitted) else "unknown"
        if th.omitted and st == "proved":
            st = "partial"
        th.status = st


# ---------------------------------------------------------------------------- running


def run_tlapm(
    proof_path: str,
    *,
    timeout: float | None = 600,
    on_progress: Callable[[str], None] | None = None,
    cancel_event: threading.Event | None = None,
    use_fingerprints: bool = True,
    report: ProofReport | None = None,
) -> ProofReport:
    """Check every proof in ``proof_path`` with tlapm.

    Returns a :class:`ProofReport` with ``obligations``, ``tlapm_*`` fields and,
    when ``report`` (the static outline from :mod:`tlaviz.proofs`) is given, the
    theorem/step statuses filled in.  tlapm's fingerprints (cached results of
    earlier runs) are reused unless ``use_fingerprints`` is False."""
    path = os.path.abspath(proof_path)
    module = Path(path).stem
    base = report if report is not None else ProofReport(module=module, path=path)
    base.path = base.path or path
    try:
        exe = find_tlapm()
    except TlapmNotFound as exc:
        base.tlapm_ran = False
        base.tlapm_status = "not_run"
        base.tlapm_summary = str(exc)
        apply_obligations(base)
        return base
    cmd = [exe, "--toolbox", "0", "0", "--strict", "--cache-dir", _cache_dir(path), "-I", os.path.dirname(path)]
    if not use_fingerprints:
        cmd.append("--nofp")
    cmd.append(path)
    workdir = tempfile.mkdtemp(prefix="tlaviz-tlapm-")
    chunks: list[str] = []
    interruption: str | None = None
    try:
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
        total = [0]
        done: set[str] = set()

        def reader() -> None:
            assert proc.stdout is not None
            cur: dict[str, str] = {}
            for line in proc.stdout:
                chunks.append(line)
                if on_progress is None:
                    continue
                if line.startswith("@!!count:"):
                    total[0] = int(line.split(":", 1)[1] or 0)
                elif line.startswith("@!!id:"):
                    cur["id"] = line.split(":", 1)[1].strip()
                elif line.startswith("@!!status:"):
                    st = line.split(":", 1)[1].strip()
                    if st not in _INTERIM and cur.get("id") and cur["id"] not in done:
                        done.add(cur["id"])
                        try:
                            on_progress(f"Checking the proof of {module}: {len(done)} of {total[0] or '?'} obligations done…")
                        except Exception:
                            pass

        t = threading.Thread(target=reader, daemon=True)
        t.start()
        deadline = None if timeout is None else time.monotonic() + timeout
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
        code = proc.returncode
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
    parsed = parse_tlapm_output("".join(chunks), module, code)
    base.obligations = parsed.obligations
    base.tlapm_ran = True
    base.tlapm_output = parsed.tlapm_output
    base.tlapm_summary = parsed.tlapm_summary
    base.tlapm_version = parsed.tlapm_version
    base.tlapm_exit_code = code
    base.tlapm_status = interruption or parsed.tlapm_status
    if interruption:
        base.tlapm_summary = f"tlapm was stopped ({interruption}) before finishing."
    apply_obligations(base)
    return base
