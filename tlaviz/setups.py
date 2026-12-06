"""Compare the setups (``.cfg`` files) of one model.

A *setup* is one TLC configuration of a spec: the sizes (constant values), the
rules it checks (INVARIANT / PROPERTY), which behavior it explores
(SPECIFICATION or INIT/NEXT, with or without fairness) and options such as
deadlock checking.  The ``.tla`` model is the same in every setup, so a
reviewer needs to see exactly what differs between them: "the model passed"
only ever means "passed in these setups, at these sizes, checking these rules".

Everything here comes from parsing the ``.cfg`` files and the spec's
definitions; nothing is evaluated or guessed.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

from .cfg import read_cfg
from .ir import ROLE_FAIRNESS, ModelConfig, SpecIR

_COMMENT_LINE = re.compile(r"^\s*\\\*\s?(.*)$")
_SET_LITERAL = re.compile(r"^\{(.*)\}$", re.S)
_FAIRNESS_TOKEN = re.compile(r"\b(?:WF|SF)_")


@dataclass
class SetupConstant:
    name: str
    value: str  # verbatim cfg text, e.g. "{c1, c2}", "3", "<- ModelKeyShard"
    phrase: str  # plain words, e.g. "2 values: c1, c2", "3", "defined by ModelKeyShard"
    count: int | None = None  # number of elements for set literals
    differs: bool = False  # value differs from (or is missing in) another setup of the same model


@dataclass
class Setup:
    cfg: str  # path as given (usually relative to the workspace root)
    name: str  # file stem, e.g. "ShardTransactionsDeep"
    note: str | None  # the cfg's leading comment, written by the author (not verified)
    behavior: str  # "Spec" / "FairSpec" / "Init + Next"
    fairness: bool | None  # True if the behavior includes fairness (WF_/SF_); None if unknown
    invariants: list[str] = field(default_factory=list)
    properties: list[str] = field(default_factory=list)
    deadlock_checked: bool = True
    constants: list[SetupConstant] = field(default_factory=list)
    constraints: list[str] = field(default_factory=list)  # CONSTRAINT / ACTION_CONSTRAINT limits on exploration
    symmetry: str | None = None
    differences: list[str] = field(default_factory=list)  # plain-English summary of what is special about this setup
    errors: list[str] = field(default_factory=list)


def _leading_note(path: str) -> str | None:
    try:
        lines = Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return None
    note: list[str] = []
    for line in lines:
        if not line.strip():
            if note:
                break
            continue
        m = _COMMENT_LINE.match(line)
        if not m:
            break
        note.append(m.group(1).strip())
    text = " ".join(t for t in note if t)
    return text or None


def _split_top(text: str) -> list[str]:
    parts, depth, cur = [], 0, []
    for ch in text:
        if ch in "{<(":
            depth += 1
        elif ch in "}>)":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _constant(name: str, model: ModelConfig) -> SetupConstant:
    if name in model.overrides:
        target = model.overrides[name]
        return SetupConstant(name, f"<- {target}", f"defined by {target}")
    value = " ".join(model.constants[name].split())
    m = _SET_LITERAL.match(value)
    if m:
        items = _split_top(m.group(1))
        if not items:
            return SetupConstant(name, value, "no values (empty)", count=0)
        noun = "value" if len(items) == 1 else "values"
        return SetupConstant(name, value, f"{len(items)} {noun}: {', '.join(items)}", count=len(items))
    return SetupConstant(name, value, value)


def _defs(spec: SpecIR | None) -> dict:
    out = {}
    if spec is None:
        return out
    for mod in spec.modules.values():
        for d in mod.definitions:
            out.setdefault(d.name, d)
    return out


def _has_fairness(name: str, defs: dict, seen: set[str] | None = None) -> bool | None:
    d = defs.get(name)
    if d is None:
        return None
    seen = seen or set()
    if name in seen:
        return False
    seen.add(name)
    if ROLE_FAIRNESS in d.roles or _FAIRNESS_TOKEN.search(d.body_source or ""):
        return True
    return any(_has_fairness(c, defs, seen) for c in d.calls if c in defs)


def _short(c: SetupConstant) -> str:
    if c.count is not None:
        m = _SET_LITERAL.match(c.value)
        return ", ".join(_split_top(m.group(1))) if m and c.count else "none"
    return c.phrase


def _coverage(what: str, checked: list[str], union: list[str]) -> str:
    if not union:
        return ""
    if not checked:
        return f"checks none of the {len(union)} {what}"
    if len(checked) == len(union):
        return f"checks all {len(union)} {what}"
    skipped = [n for n in union if n not in checked]
    return f"checks {len(checked)} of {len(union)} {what} (not: {', '.join(skipped)})"


def compare_setups(cfg_paths: list[str], spec: SpecIR | None = None) -> list[Setup]:
    """Describe each setup and mark what differs between them (deterministic; input order kept)."""
    defs = _defs(spec)
    parsed: list[tuple[str, ModelConfig | None, list[str]]] = []
    for path in cfg_paths:
        try:
            model, diags = read_cfg(path)
            parsed.append((path, model, [d.message for d in diags if d.severity == "error"]))
        except OSError as exc:
            parsed.append((path, None, [str(exc)]))

    setups: list[Setup] = []
    for path, model, errors in parsed:
        name = Path(path).stem
        if model is None:
            setups.append(Setup(path, name, None, "unknown", None, errors=errors))
            continue
        if model.specification:
            behavior = model.specification
            fairness = _has_fairness(model.specification, defs)
        else:
            behavior = f"{model.init or '?'} + {model.next or '?'}"
            fairness = False
        names = list(dict.fromkeys(list(model.constants) + list(model.overrides)))
        setups.append(Setup(
            cfg=path,
            name=name,
            note=_leading_note(path),
            behavior=behavior,
            fairness=fairness,
            invariants=list(model.invariants),
            properties=list(model.properties),
            deadlock_checked=model.check_deadlock,
            constants=[_constant(n, model) for n in names],
            constraints=list(model.constraints) + list(model.action_constraints),
            symmetry=model.symmetry,
            errors=errors,
        ))

    # Mark constants whose value is not the same in every (parsed) setup.
    valid = [s for s in setups if not s.errors or s.constants]
    all_names = sorted({c.name for s in valid for c in s.constants})
    for cname in all_names:
        values = {next((c.value for c in s.constants if c.name == cname), None) for s in valid}
        if len(values) > 1:
            for s in valid:
                for c in s.constants:
                    if c.name == cname:
                        c.differs = True

    if len(valid) > 1:
        all_inv = list(dict.fromkeys(i for s in valid for i in s.invariants))
        all_prop = list(dict.fromkeys(p for s in valid for p in s.properties))
        behaviors = {s.behavior for s in valid}
        deadlocks = {s.deadlock_checked for s in valid}
        for s in valid:
            diff: list[str] = []
            sizes = [c for c in s.constants if c.differs]
            if sizes:
                diff.append("sizes: " + "; ".join(f"{c.name}: {_short(c)}" for c in sizes))
            missing = [n for n in all_names if n not in {c.name for c in s.constants}]
            if missing:
                diff.append("does not set: " + ", ".join(missing))
            diff.append(_coverage("rules that must always hold", s.invariants, all_inv))
            if all_prop:
                diff.append(_coverage("over-time properties", s.properties, all_prop))
            if len(behaviors) > 1:
                diff.append(f"explores {s.behavior}" + (" (with fairness assumptions)" if s.fairness else ""))
            if len(deadlocks) > 1 and not s.deadlock_checked:
                diff.append("does not report stuck states")
            if s.constraints:
                diff.append("limits exploration with: " + ", ".join(s.constraints))
            s.differences = [d for d in diff if d]
    return setups
