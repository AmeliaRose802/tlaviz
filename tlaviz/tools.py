"""Locate Java / tla2tools.jar and run TLA+ tools as subprocesses."""

from __future__ import annotations

import os
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path


class ToolNotFound(RuntimeError):
    pass


def find_java() -> str:
    java_home = os.environ.get("JAVA_HOME")
    if java_home:
        candidate = Path(java_home) / "bin" / "java"
        if candidate.exists():
            return str(candidate)
    java = shutil.which("java")
    if not java:
        raise ToolNotFound("Java not found. Install a JDK (11+) or set JAVA_HOME.")
    return java


def find_tla2tools() -> str:
    env = os.environ.get("TLAVIZ_TLA2TOOLS")
    if env:
        if Path(env).is_file():
            return env
        raise ToolNotFound(f"TLAVIZ_TLA2TOOLS points to a missing file: {env}")
    default = Path.home() / ".local" / "share" / "tlaplus" / "tla2tools.jar"
    if default.is_file():
        return str(default)
    tlc = shutil.which("tlc")
    if tlc:
        sibling = Path(tlc).resolve().parent / "tla2tools.jar"
        if sibling.is_file():
            return str(sibling)
    raise ToolNotFound(
        "tla2tools.jar not found. Download it from https://github.com/tlaplus/tlaplus/releases "
        "and set TLAVIZ_TLA2TOOLS=/path/to/tla2tools.jar."
    )


@dataclass
class ProcResult:
    returncode: int
    stdout: str
    stderr: str
    timed_out: bool = False


def java_cmd(
    main_class: str, args: list[str], *, heap: str = "1g", jvm_args: list[str] | None = None
) -> list[str]:
    """Build a ``java`` command line; ``jvm_args`` (e.g. ``-Dkey=value``) go before ``-cp``."""
    return [
        find_java(),
        "-XX:+UseParallelGC",
        f"-Xmx{heap}",
        *(jvm_args or []),
        "-cp",
        find_tla2tools(),
        main_class,
        *args,
    ]


def run(cmd: list[str], *, cwd: str | None = None, timeout: float | None = 120) -> ProcResult:
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout,
            errors="replace",
        )
        return ProcResult(proc.returncode, proc.stdout, proc.stderr)
    except subprocess.TimeoutExpired as exc:
        def _s(v: object) -> str:
            if isinstance(v, bytes):
                return v.decode(errors="replace")
            return v or ""  # type: ignore[return-value]

        return ProcResult(-1, _s(exc.stdout), _s(exc.stderr), timed_out=True)
