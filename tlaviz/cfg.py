"""Parser for TLC model configuration (``.cfg``) files.

Grammar handled (TLC 2.x)::

    Config      ::= Statement*
    Statement   ::= ("CONSTANT" | "CONSTANTS") ConstStmt*
                  | "INIT" Name | "NEXT" Name | "SPECIFICATION" Name
                  | ("INVARIANT" | "INVARIANTS") Name*
                  | ("PROPERTY" | "PROPERTIES") Name*
                  | ("CONSTRAINT" | "CONSTRAINTS") Name*
                  | ("ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS") Name*
                  | "SYMMETRY" Name | "VIEW" Name | "ALIAS" Name | "POSTCONDITION" Name
                  | "CHECK_DEADLOCK" ("TRUE" | "FALSE")
    ConstStmt   ::= Name "=" ["[" Module "]"] Value
                  | Name "<-" ["[" Module "]"] Name
    Value       ::= Number | String | "TRUE" | "FALSE" | ModelValue
                  | "{" [Value ("," Value)*] "}" | "<<" [Value ("," Value)*] ">>"

Comments are ``\\* ...`` to end of line and nestable ``(* ... *)``.

In an ``=`` assignment every identifier in the value (other than ``TRUE`` /
``FALSE``) is a *model value* (TLC never evaluates TLA+ expressions there), so
:attr:`ModelConfig.model_values` collects them.  ``<-`` right-hand sides are
operator names and are recorded verbatim in :attr:`ModelConfig.overrides`
(``"[M] Def"`` for module-scoped overrides).
"""

from __future__ import annotations

import re
from dataclasses import dataclass

from .ir import Diagnostic, ModelConfig

KEYWORDS = {
    "CONSTANT",
    "CONSTANTS",
    "INIT",
    "NEXT",
    "SPECIFICATION",
    "INVARIANT",
    "INVARIANTS",
    "PROPERTY",
    "PROPERTIES",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "SYMMETRY",
    "VIEW",
    "ALIAS",
    "POSTCONDITION",
    "CHECK_DEADLOCK",
}


@dataclass
class _Tok:
    kind: str  # "id" | "num" | "str" | "sym"
    text: str
    start: int
    end: int
    line: int
    col: int


_TOKEN_RE = re.compile(
    r"""
    (?P<str>"(?:[^"\\\n]|\\.)*")
  | (?P<num>-?\d+(?![A-Za-z_]))
  | (?P<id>[A-Za-z0-9_]+)
  | (?P<sym><-|<<|>>|==|[=\{\}\[\],!()])
    """,
    re.VERBOSE,
)


def _strip_comments(text: str) -> tuple[str, list[tuple[int, str]]]:
    """Replace comments with spaces (keeping offsets/newlines); report unterminated ones."""
    out = list(text)
    errors: list[tuple[int, str]] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"' and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        if text.startswith("\\*", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
            continue
        if text.startswith("(*", i):
            depth = 0
            j = i
            while j < n:
                if text.startswith("(*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*)", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            if depth != 0:
                errors.append((i, "Unterminated comment"))
            for k in range(i, min(j, n)):
                if out[k] != "\n":
                    out[k] = " "
            i = j
            continue
        i += 1
    return "".join(out), errors


def _line_col(text: str, pos: int) -> tuple[int, int]:
    line = text.count("\n", 0, pos) + 1
    col = pos - (text.rfind("\n", 0, pos) + 1) + 1
    return line, col


def _tokenize(text: str) -> tuple[list[_Tok], list[tuple[int, str]]]:
    clean, errors = _strip_comments(text)
    toks: list[_Tok] = []
    pos = 0
    n = len(clean)
    while pos < n:
        if clean[pos].isspace():
            pos += 1
            continue
        m = _TOKEN_RE.match(clean, pos)
        if not m:
            errors.append((pos, f"Unexpected character {clean[pos]!r}"))
            pos += 1
            continue
        kind = m.lastgroup or "sym"
        line, col = _line_col(text, m.start())
        toks.append(_Tok(kind, m.group(0), m.start(), m.end(), line, col))
        pos = m.end()
    return toks, errors


def parse_cfg_with_diagnostics(text: str, path: str | None = None) -> tuple[ModelConfig, list[Diagnostic]]:
    """Parse a TLC ``.cfg`` file; problems are reported as diagnostics (never raises)."""
    cfg = ModelConfig(path=path)
    toks, errs = _tokenize(text)
    diags: list[Diagnostic] = []
    for pos, msg in errs:
        line, col = _line_col(text, pos)
        diags.append(Diagnostic("error", msg, path, line, col, source="cfg"))
    model_values: set[str] = set()
    i = 0
    n = len(toks)

    def err(tok: _Tok | None, msg: str) -> None:
        if tok is None:
            diags.append(Diagnostic("error", msg, path, source="cfg"))
        else:
            diags.append(Diagnostic("error", msg, path, tok.line, tok.col, source="cfg"))

    def is_kw(t: _Tok) -> bool:
        return t.kind == "id" and t.text in KEYWORDS

    def names_until_keyword() -> list[str]:
        nonlocal i
        out = []
        while i < n and not is_kw(toks[i]):
            t = toks[i]
            if t.kind == "id":
                out.append(t.text)
            elif t.text != ",":
                err(t, f"Unexpected {t.text!r}")
            i += 1
        return out

    def single_name(kw: _Tok) -> str | None:
        names = names_until_keyword()
        if not names:
            err(kw, f"{kw.text} expects a name")
            return None
        if len(names) > 1:
            err(kw, f"{kw.text} expects a single name, got {len(names)}")
        return names[-1]

    def value_text(a: int, b: int) -> str:
        """Verbatim source text of tokens ``a..b-1`` (whitespace runs collapsed)."""
        if a >= b:
            return ""
        raw = text[toks[a].start : toks[b - 1].end]
        if "\n" in raw or "\\*" in raw or "(*" in raw:
            # Rebuild from tokens to drop comments / line breaks.
            parts: list[str] = []
            for t in toks[a:b]:
                if t.text == ",":
                    parts.append(", ")
                elif t.text in ("{", "<<", "[") or (parts and parts[-1] in ("{", "<<", "[")):
                    parts.append(t.text)
                elif t.text in ("}", ">>", "]"):
                    parts.append(t.text)
                else:
                    if parts and not parts[-1].endswith((" ", "{", "<<", "[")):
                        parts.append(" ")
                    parts.append(t.text)
            return "".join(parts).strip()
        return re.sub(r"\s+", " ", raw)

    def parse_value() -> tuple[int, int] | None:
        """Consume one value; return its token range."""
        nonlocal i
        if i >= n:
            return None
        start = i
        t = toks[i]
        if t.text in ("{", "<<"):
            close = "}" if t.text == "{" else ">>"
            depth = 0
            while i < n:
                tt = toks[i].text
                if tt in ("{", "<<"):
                    depth += 1
                elif tt in ("}", ">>"):
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
                elif is_kw(toks[i]):
                    err(t, f"Unterminated {t.text!r} (expected {close!r})")
                    break
                i += 1
            else:
                err(t, f"Unterminated {t.text!r} (expected {close!r})")
            for tok in toks[start:i]:
                if tok.kind == "id" and tok.text not in ("TRUE", "FALSE"):
                    model_values.add(tok.text)
            return start, i
        if t.kind in ("num", "str"):
            i += 1
            return start, i
        if t.kind == "id" and not is_kw(t):
            if t.text not in ("TRUE", "FALSE"):
                model_values.add(t.text)
            i += 1
            return start, i
        return None

    def module_prefix() -> str:
        """Optional ``[Module]`` prefix (module-scoped assignment/override)."""
        nonlocal i
        if i + 2 < n and toks[i].text == "[" and toks[i + 1].kind == "id" and toks[i + 2].text == "]":
            s = f"[{toks[i + 1].text}] "
            i += 3
            return s
        return ""

    while i < n:
        t = toks[i]
        if not is_kw(t):
            err(t, f"Unexpected {t.text!r} (expected a configuration keyword)")
            i += 1
            continue
        kw = t.text
        i += 1
        if kw in ("CONSTANT", "CONSTANTS"):
            while i < n and not is_kw(toks[i]):
                name_tok = toks[i]
                if name_tok.text == ",":
                    i += 1
                    continue
                if name_tok.kind != "id":
                    err(name_tok, f"Expected a constant name, got {name_tok.text!r}")
                    i += 1
                    continue
                name = name_tok.text
                i += 1
                # Operator-constant parameters, e.g. ``F(a, b) = ...`` are not valid TLC cfg; skip.
                if i < n and toks[i].text == "=":
                    i += 1
                    prefix = module_prefix()
                    rng = parse_value()
                    if rng is None:
                        err(name_tok, f"Missing value for constant {name}")
                        continue
                    cfg.constants[name] = prefix + value_text(*rng)
                elif i < n and toks[i].text == "<-":
                    i += 1
                    prefix = module_prefix()
                    if i < n and toks[i].kind == "id" and not is_kw(toks[i]):
                        cfg.overrides[name] = prefix + toks[i].text
                        i += 1
                    else:
                        err(name_tok, f"Missing replacement for {name} <-")
                else:
                    err(name_tok, f"Constant {name} has no '=' or '<-' assignment")
        elif kw == "INIT":
            cfg.init = single_name(t)
        elif kw == "NEXT":
            cfg.next = single_name(t)
        elif kw == "SPECIFICATION":
            cfg.specification = single_name(t)
        elif kw in ("INVARIANT", "INVARIANTS"):
            cfg.invariants.extend(names_until_keyword())
        elif kw in ("PROPERTY", "PROPERTIES"):
            cfg.properties.extend(names_until_keyword())
        elif kw in ("CONSTRAINT", "CONSTRAINTS"):
            cfg.constraints.extend(names_until_keyword())
        elif kw in ("ACTION_CONSTRAINT", "ACTION_CONSTRAINTS"):
            cfg.action_constraints.extend(names_until_keyword())
        elif kw == "SYMMETRY":
            cfg.symmetry = single_name(t)
        elif kw == "VIEW":
            cfg.view = single_name(t)
        elif kw == "ALIAS":
            cfg.alias = single_name(t)
        elif kw == "POSTCONDITION":
            cfg.postcondition = single_name(t)
        elif kw == "CHECK_DEADLOCK":
            vals = names_until_keyword()
            if len(vals) == 1 and vals[0] in ("TRUE", "FALSE"):
                cfg.check_deadlock = vals[0] == "TRUE"
            else:
                err(t, "CHECK_DEADLOCK expects TRUE or FALSE")
    cfg.model_values = sorted(model_values)
    return cfg, diags


def parse_cfg(text: str, path: str | None = None) -> ModelConfig:
    """Parse a TLC ``.cfg`` file into a :class:`~tlaviz.ir.ModelConfig`."""
    return parse_cfg_with_diagnostics(text, path)[0]


def read_cfg(path: str) -> tuple[ModelConfig, list[Diagnostic]]:
    with open(path, encoding="utf-8", errors="replace") as fh:
        return parse_cfg_with_diagnostics(fh.read(), path)
