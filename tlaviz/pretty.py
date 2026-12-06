"""Token-based ASCII → Unicode prettifier for TLA+ source, plus a TLA+ value formatter.

:func:`prettify` rewrites ASCII TLA+ operators (``/\\``, ``\\in``, ``|->`` ...) to
their conventional Unicode symbols (``∧``, ``∈``, ``↦`` ...).  It works on a
proper token stream, so it

* never touches string literals or comments (``\\* ...``, nested ``(* ... *)``),
* never alters identifiers (``x_in``, ``WF_vars``) or number literals
  (``\\o17``, ``\\b101``, ``\\hFF``),
* leaves unknown backslash words (e.g. ``\\int``) and module delimiter lines
  (``----``, ``====``) unchanged,
* preserves the alignment of ``/\\`` / ``\\/`` bullet lists (which is
  *semantically significant* in TLA+): a token that starts at the same column
  as an identical token leading another line keeps its column - the characters
  saved by shorter symbols earlier on the line are re-inserted into the
  whitespace before it.
"""

from __future__ import annotations

import re
from typing import Any

# Symbolic (non-word) operators; matched longest-first.  ``None`` = keep verbatim
# (listed so that e.g. ``-+->`` is not split into ``-`` ``+`` ``->``).
_SYMBOLS: dict[str, str | None] = {
    "<=>": "⇔",
    "|->": "↦",
    "-+->": None,
    "::=": None,
    "/\\": "∧",
    "\\/": "∨",
    "=>": "⇒",
    "==": "≜",
    "=<": "≤",
    "<=": "≤",
    ">=": "≥",
    "/=": "≠",
    "#": "≠",
    "~>": "↝",
    "~": "¬",
    "->": "→",
    "<-": "←",
    "<<": "⟨",
    ">>": "⟩",
    "[]": "□",
    "<>": "◇",
    "|-": "⊢",
    "=|": None,
    "|=": None,
    "-|": None,
    "...": None,
    "..": None,
    ":>": None,
    "@@": None,
    "||": None,
    "&&": None,
    "##": None,
    "++": None,
    "--": None,
    "**": None,
    "^^": None,
    "%%": None,
    "$$": None,
    "^+": None,
    "^*": None,
    "^#": None,
}

_WORDS: dict[str, str] = {
    "in": "∈",
    "notin": "∉",
    "A": "∀",
    "E": "∃",
    "AA": "∀∀",
    "EE": "∃∃",
    "X": "×",
    "times": "×",
    "o": "∘",
    "circ": "∘",
    "cup": "∪",
    "union": "∪",
    "cap": "∩",
    "intersect": "∩",
    "subseteq": "⊆",
    "subset": "⊂",
    "supseteq": "⊇",
    "supset": "⊃",
    "div": "÷",
    "leq": "≤",
    "geq": "≥",
    "lnot": "¬",
    "neg": "¬",
    "land": "∧",
    "lor": "∨",
    "equiv": "≡",
    "cdot": "⋅",
    "prec": "≺",
    "preceq": "⪯",
    "succ": "≻",
    "succeq": "⪰",
    "ll": "≪",
    "gg": "≫",
    "sim": "∼",
    "simeq": "≃",
    "approx": "≈",
    "cong": "≅",
    "doteq": "≐",
    "propto": "∝",
    "oplus": "⊕",
    "ominus": "⊖",
    "otimes": "⊗",
    "oslash": "⊘",
    "odot": "⊙",
    "uplus": "⊎",
    "sqcap": "⊓",
    "sqcup": "⊔",
    "sqsubseteq": "⊑",
    "sqsupseteq": "⊒",
    "sqsubset": "⊏",
    "sqsupset": "⊐",
    "star": "⋆",
    "bullet": "∙",
    "bigcirc": "◯",
    "wr": "≀",
    "asymp": "≍",
}

_SYMBOL_KEYS = sorted(_SYMBOLS, key=len, reverse=True)
_IDENT = re.compile(r"[A-Za-z0-9_]+")
_BACKSLASH_WORD = re.compile(r"\\([A-Za-z]+)(?![A-Za-z0-9_])")
_NUMBER_PREFIX = re.compile(r"\\[bBoOhH][0-9A-Fa-f]+")
_DELIM_LINE = re.compile(r"-{4,}|={4,}")


def tokenize(text: str) -> list[tuple[str, str]]:
    """Split TLA+ text into ``(kind, text)`` tokens.

    kinds: ``ws`` (no newline), ``nl``, ``comment``, ``string``, ``ident``,
    ``op`` (a recognized operator), ``other``.  ``"".join(texts) == text`` always.
    """
    toks: list[tuple[str, str]] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == "\n":
            toks.append(("nl", c))
            i += 1
        elif c in " \t\r\f":
            j = i
            while j < n and text[j] in " \t\r\f":
                j += 1
            toks.append(("ws", text[i:j]))
            i = j
        elif text.startswith("\\*", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            toks.append(("comment", text[i:j]))
            i = j
        elif text.startswith("(*", i):
            depth, j = 0, i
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
            toks.append(("comment", text[i:j]))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"' and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            toks.append(("string", text[i:j]))
            i = j
        elif c.isalnum() or c == "_":
            m = _IDENT.match(text, i)
            assert m
            toks.append(("ident", m.group()))
            i = m.end()
        else:
            m = _DELIM_LINE.match(text, i)
            if m:
                toks.append(("other", m.group()))
                i = m.end()
                continue
            if c == "\\":
                # A whole backslash word (``\in``); ``\int`` / ``\hFF`` stay verbatim.
                w = _BACKSLASH_WORD.match(text, i)
                if w:
                    toks.append(("op" if w.group(1) in _WORDS else "other", w.group()))
                    i = w.end()
                    continue
                # Number literals such as ``\o17`` (octal), ``\b101``, ``\h1F``.
                m = _NUMBER_PREFIX.match(text, i)
                if m:
                    toks.append(("other", m.group()))
                    i = m.end()
                    continue
            for sym in _SYMBOL_KEYS:
                if text.startswith(sym, i):
                    toks.append(("op", sym))
                    i += len(sym)
                    break
            else:
                toks.append(("other", c))
                i += 1
    return toks


def _replacement(tok: str) -> str | None:
    if tok.startswith("\\") and tok[1:] in _WORDS:
        return _WORDS[tok[1:]]
    return _SYMBOLS.get(tok)


def prettify(text: str) -> str:
    """Return ``text`` with ASCII TLA+ operators replaced by Unicode symbols."""
    toks = tokenize(text)
    # Leading token of each indented line, by column: a token that also starts at
    # that column on another line (e.g. a /\ or \/ bullet) must keep its column so
    # that junction-list alignment (semantically significant) is preserved.
    leaders: dict[int, set[str]] = {}
    col, at_start = 0, True
    for kind, tok in toks:
        if kind == "nl":
            col, at_start = 0, True
            continue
        if kind != "ws" and at_start and col > 0:
            leaders.setdefault(col, set()).add(tok)
        if kind != "ws":
            at_start = False
        col = len(tok) - tok.rfind("\n") - 1 if "\n" in tok else col + len(tok)
    out: list[str] = []
    col = 0
    deficit = 0  # columns lost on the current line so far
    pending_ws: int | None = None  # index in ``out`` of the whitespace run just emitted
    for kind, tok in toks:
        if kind == "nl":
            out.append(tok)
            col, deficit, pending_ws = 0, 0, None
            continue
        if kind == "ws":
            out.append(tok)
            pending_ws = len(out) - 1 if col > 0 else None
            col += len(tok)
            continue
        if deficit and pending_ws is not None and tok in leaders.get(col, ()):
            out[pending_ws] += " " * deficit
            deficit = 0
        pending_ws = None
        if kind == "op":
            rep = _replacement(tok)
            if rep is not None:
                out.append(rep)
                deficit += len(tok) - len(rep)
                col += len(tok)
                continue
        out.append(tok)
        if "\n" in tok:  # multi-line comment
            col = len(tok) - tok.rfind("\n") - 1
            deficit = 0
        else:
            col += len(tok)
    return "".join(out)


# ---------------------------------------------------------------------------
# Tagged TLA+ value formatting (see tlaviz.results)
# ---------------------------------------------------------------------------


def _fmt_string(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t") + '"'


def format_value(value: Any, *, _top: bool = True) -> str:
    """Format a tagged TLA+ value (``{"t": ..., "v": ...}``) as TLA+ text (TLC style)."""
    if not isinstance(value, dict) or "t" not in value:
        return str(value)
    t, v = value["t"], value.get("v")

    def sub(x: Any) -> str:
        return format_value(x, _top=False)

    if t == "int":
        return str(v)
    if t == "bool":
        return "TRUE" if v else "FALSE"
    if t == "str":
        return _fmt_string(str(v))
    if t == "model":
        return str(v)
    if t == "set":
        return "{" + ", ".join(sub(x) for x in v) + "}"
    if t == "seq":
        return "<<" + ", ".join(sub(x) for x in v) + ">>"
    if t == "record":
        if not v:
            return "<<>>"
        return "[" + ", ".join(f"{k} |-> {sub(x)}" for k, x in v) + "]"
    if t == "fn":
        if not v:
            return "<<>>"
        return "(" + " @@ ".join(f"{sub(k)} :> {sub(x)}" for k, x in v) + ")"
    if t == "raw":
        return str(v) if _top else f"({v})"
    return str(v)


def value_text(value: Any) -> str:
    """Format a value with the TLC integration's printer when available (else :func:`format_value`)."""
    for mod_name in ("tlaviz.tlc_values", "tlaviz.tlc"):
        try:
            mod = __import__(mod_name, fromlist=["format_value"])
            return mod.format_value(value)
        except Exception:
            continue
    return format_value(value)
