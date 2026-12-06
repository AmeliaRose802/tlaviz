"""Parse and print TLA+ values in the syntax TLC uses when printing states.

The tagged JSON value format is documented in :mod:`tlaviz.results`.

TLC 2.19 prints fully evaluated values with this grammar (verified empirically)::

    value   ::= int | TRUE | FALSE | string | modelvalue | interval
              | "{" [value {"," value}] "}"                 set (normalized order)
              | "<<" [value {"," value}] ">>"               tuple/sequence, also
                                                            functions with domain 1..n
              | "[" field "|->" value {"," field "|->" value} "]"
                                                            record, i.e. function whose
                                                            domain is a set of identifier strings
              | "(" value ":>" value {"@@" value ":>" value} ")"   any other function
    interval ::= int ".." int                               e.g. 1..3 (lazy set kept as interval)

Values may be wrapped over several lines (whitespace is insignificant outside
strings).  Anything else (``Nat``, ``Seq({1})``, ``SUBSET``-free lazy values that
TLC prints symbolically, Java objects, ...) cannot be parsed and is returned as
``{"t": "raw", "v": text}`` - we never guess.
"""

from __future__ import annotations

import re
from typing import Any

TLAValue = dict[str, Any]

# Intervals ``a..b`` with at most this many elements are expanded into explicit
# sets (TLC treats ``1..3 = {1, 2, 3}``); larger ones are kept as raw text.
MAX_INTERVAL_EXPANSION = 10_000

# Identifiers that TLC may print bare but which are *not* model values.
# ``null`` is how TLC prints a variable that an action left unassigned.
_NOT_MODEL_VALUES = frozenset({"Nat", "Int", "Real", "STRING", "BOOLEAN", "null"})

# TLA+ reserved words: never valid as record field names in TLA+ source.
RESERVED_WORDS = frozenset(
    """ASSUME ASSUMPTION AXIOM BOOLEAN CASE CHOOSE CONSTANT CONSTANTS DOMAIN ELSE ENABLED
    EXCEPT EXTENDS IF IN INSTANCE LET LOCAL MODULE OTHER SF_ STRING SUBSET THEN THEOREM
    UNCHANGED UNION VARIABLE VARIABLES WF_ WITH LAMBDA ACTION ASSUMPTION BY COROLLARY DEF
    DEFINE DEFS ELIF HAVE HIDE LEMMA NEW OBVIOUS OMITTED ONLY PICK PROOF PROPOSITION PROVE
    QED RECURSIVE STATE SUFFICES TAKE TEMPORAL USE WITNESS TRUE FALSE""".split()
)

_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


class ValueSyntaxError(ValueError):
    pass


# --------------------------------------------------------------------------- lexer

_TOKEN_RE = re.compile(
    r"""
    (?P<ws>\s+)
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<interval>-?\d+\.\.-?\d+(?![\w.]))
  | (?P<int>-?\d+(?![\w.]))
  | (?P<ident>[A-Za-z_][A-Za-z0-9_]*)
  | (?P<op><<|>>|\|->|:>|@@|[{}\[\](),])
    """,
    re.VERBOSE | re.DOTALL,
)

_STRING_ESCAPES = {'"': '"', "\\": "\\", "n": "\n", "t": "\t", "r": "\r", "f": "\f"}
_STRING_UNESCAPES = {v: "\\" + k for k, v in _STRING_ESCAPES.items()}


def _tokenize(text: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    pos = 0
    while pos < len(text):
        m = _TOKEN_RE.match(text, pos)
        if not m:
            raise ValueSyntaxError(f"unexpected character {text[pos]!r} at offset {pos}")
        pos = m.end()
        kind = m.lastgroup
        assert kind is not None
        if kind != "ws":
            tokens.append((kind, m.group()))
    return tokens


def _unescape_string(lit: str) -> str:
    body = lit[1:-1]
    out: list[str] = []
    i = 0
    while i < len(body):
        c = body[i]
        if c == "\\":
            nxt = body[i + 1]  # the lexer guarantees a following character
            if nxt not in _STRING_ESCAPES:
                raise ValueSyntaxError(f"unknown string escape \\{nxt}")
            out.append(_STRING_ESCAPES[nxt])
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


# --------------------------------------------------------------------------- parser


class _Parser:
    def __init__(self, tokens: list[tuple[str, str]]):
        self.toks = tokens
        self.i = 0

    def peek(self) -> tuple[str, str] | None:
        return self.toks[self.i] if self.i < len(self.toks) else None

    def next(self) -> tuple[str, str]:
        tok = self.peek()
        if tok is None:
            raise ValueSyntaxError("unexpected end of value")
        self.i += 1
        return tok

    def expect(self, text: str) -> None:
        kind, val = self.next()
        if val != text or kind == "str":
            raise ValueSyntaxError(f"expected {text!r}, found {val!r}")

    def at(self, text: str) -> bool:
        tok = self.peek()
        return tok is not None and tok[0] == "op" and tok[1] == text

    def value(self) -> TLAValue:
        kind, val = self.next()
        if kind == "int":
            return {"t": "int", "v": int(val)}
        if kind == "interval":
            lo_s, hi_s = re.match(r"(-?\d+)\.\.(-?\d+)", val).groups()  # type: ignore[union-attr]
            lo, hi = int(lo_s), int(hi_s)
            if hi - lo + 1 > MAX_INTERVAL_EXPANSION:
                return {"t": "raw", "v": val}
            return {"t": "set", "v": [{"t": "int", "v": n} for n in range(lo, hi + 1)]}
        if kind == "str":
            return {"t": "str", "v": _unescape_string(val)}
        if kind == "ident":
            if val == "TRUE":
                return {"t": "bool", "v": True}
            if val == "FALSE":
                return {"t": "bool", "v": False}
            if val in _NOT_MODEL_VALUES or val in RESERVED_WORDS:
                raise ValueSyntaxError(f"{val} is not a printable finite value")
            nxt = self.peek()
            if nxt is not None and nxt[1] in ("(", "!"):
                raise ValueSyntaxError(f"operator application {val}(...) is not a value")
            return {"t": "model", "v": val}
        if kind == "op":
            if val == "{":
                return {"t": "set", "v": self.items("}")}
            if val == "<<":
                return {"t": "seq", "v": self.items(">>")}
            if val == "[":
                return self.record()
            if val == "(":
                return self.function()
        raise ValueSyntaxError(f"unexpected token {val!r}")

    def items(self, close: str) -> list[TLAValue]:
        out: list[TLAValue] = []
        if self.at(close):
            self.next()
            return out
        while True:
            out.append(self.value())
            if self.at(","):
                self.next()
                continue
            self.expect(close)
            return out

    def record(self) -> TLAValue:
        fields: list[list[Any]] = []
        seen: set[str] = set()
        while True:
            kind, name = self.next()
            if kind != "ident":
                raise ValueSyntaxError(f"expected record field name, found {name!r}")
            if name in seen:
                raise ValueSyntaxError(f"duplicate record field {name}")
            seen.add(name)
            self.expect("|->")
            fields.append([name, self.value()])
            if self.at(","):
                self.next()
                continue
            self.expect("]")
            return {"t": "record", "v": fields}

    def function(self) -> TLAValue:
        pairs: list[list[Any]] = []
        while True:
            key = self.value()
            self.expect(":>")
            pairs.append([key, self.value()])
            if self.at("@@"):
                self.next()
                continue
            self.expect(")")
            return {"t": "fn", "v": pairs}


def parse_value(text: str) -> TLAValue:
    """Parse one value printed by TLC into the tagged format; unparseable text -> raw."""
    stripped = text.strip()
    try:
        parser = _Parser(_tokenize(stripped))
        value = parser.value()
        if parser.peek() is not None:
            raise ValueSyntaxError(f"trailing text after value: {parser.peek()[1]!r}")  # type: ignore[index]
        return value
    except (ValueSyntaxError, RecursionError):
        return {"t": "raw", "v": stripped}


_ASSIGN_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*) = (.*)\Z", re.DOTALL)


def parse_state(text: str) -> dict[str, TLAValue] | None:
    """Parse a TLC state (``/\\ v = e`` lines, or ``v = e`` for a single variable).

    Returns a dict sorted by variable name, or ``None`` if the text does not have
    the shape of a state (the caller then keeps only the raw text).
    """
    text = text.strip("\n").rstrip()
    if not text.strip():
        return {}
    lines = text.split("\n")
    conjuncts: list[str] = []
    if lines[0].startswith("/\\ "):
        for line in lines:
            if line.startswith("/\\ "):
                conjuncts.append(line[3:])
            elif conjuncts and (line.startswith(" ") or not line.strip()):
                conjuncts[-1] += "\n" + line
            else:
                return None
    else:
        conjuncts = [text]
    values: dict[str, TLAValue] = {}
    for c in conjuncts:
        m = _ASSIGN_RE.match(c)
        if not m or m.group(1) in values:
            return None
        values[m.group(1)] = parse_value(m.group(2))
    return dict(sorted(values.items()))


# --------------------------------------------------------------------------- printer


def _is_field_name(name: Any) -> bool:
    return isinstance(name, str) and bool(_IDENT_RE.match(name)) and name not in RESERVED_WORDS


def format_value(value: TLAValue) -> str:
    """Print a tagged value as a TLA+ expression in TLC's notation.

    Functions use ``:>``/``@@`` from the standard ``TLC`` module, exactly like TLC
    prints them.  ``raw`` values are emitted verbatim (parenthesized when nested).
    """
    return _fmt(value, None, 0, top=True)


def format_value_portable(value: TLAValue, model_names: dict[str, str] | None = None) -> str:
    """Like :func:`format_value` but needs no operator from any module.

    Functions become ``[k \\in {..} |-> CASE k = k1 -> (v1) [] ...]`` and model values
    are replaced through ``model_names`` (model value name -> TLA+ identifier
    denoting it).  Used to embed values in generated wrapper modules.
    """
    return _fmt(value, model_names if model_names is not None else {}, 0, top=True)


def _fmt(value: TLAValue, mv: dict[str, str] | None, depth: int, top: bool = False) -> str:
    t, v = value.get("t"), value.get("v")
    if t == "int":
        return str(int(v))
    if t == "bool":
        return "TRUE" if v else "FALSE"
    if t == "str":
        return '"' + "".join(_STRING_UNESCAPES.get(c, c) for c in v) + '"'
    if t == "model":
        if mv is not None:
            if v not in mv:
                raise KeyError(f"no identifier for model value {v}")
            return mv[v]
        return str(v)
    if t == "set":
        return "{" + ", ".join(_fmt(x, mv, depth + 1) for x in v) + "}"
    if t == "seq":
        return "<<" + ", ".join(_fmt(x, mv, depth + 1) for x in v) + ">>"
    if t == "record":
        if not v:
            return "<<>>"
        if all(_is_field_name(name) for name, _ in v):
            return "[" + ", ".join(f"{name} |-> {_fmt(x, mv, depth + 1)}" for name, x in v) + "]"
        return _fmt_fn([({"t": "str", "v": name}, x) for name, x in v], mv, depth)
    if t == "fn":
        if not v:
            return "<<>>"
        return _fmt_fn([(k, x) for k, x in v], mv, depth)
    if t == "raw":
        return str(v) if top else f"({v})"
    raise ValueError(f"not a tagged TLA+ value: {value!r}")


def _fmt_fn(pairs: list[tuple[TLAValue, TLAValue]], mv: dict[str, str] | None, depth: int) -> str:
    if mv is None:
        return "(" + " @@ ".join(f"{_fmt(k, mv, depth + 1)} :> {_fmt(x, mv, depth + 1)}" for k, x in pairs) + ")"
    var = f"TLAVIZ_k{depth}"
    dom = "{" + ", ".join(_fmt(k, mv, depth + 1) for k, _ in pairs) + "}"
    if len(pairs) == 1:
        return f"[{var} \\in {dom} |-> {_fmt(pairs[0][1], mv, depth + 1)}]"
    arms = " [] ".join(f"{var} = {_fmt(k, mv, depth + 1)} -> ({_fmt(x, mv, depth + 1)})" for k, x in pairs)
    return f"[{var} \\in {dom} |-> CASE {arms}]"


def model_values_in(value: TLAValue, out: set[str] | None = None) -> set[str]:
    """All model value names occurring in a tagged value."""
    out = set() if out is None else out
    t, v = value.get("t"), value.get("v")
    if t == "model":
        out.add(v)
    elif t in ("set", "seq"):
        for x in v:
            model_values_in(x, out)
    elif t == "record":
        for _, x in v:
            model_values_in(x, out)
    elif t == "fn":
        for k, x in v:
            model_values_in(k, out)
            model_values_in(x, out)
    return out


def contains_raw(value: TLAValue) -> bool:
    t, v = value.get("t"), value.get("v")
    if t == "raw":
        return True
    if t in ("set", "seq"):
        return any(contains_raw(x) for x in v)
    if t == "record":
        return any(contains_raw(x) for _, x in v)
    if t == "fn":
        return any(contains_raw(k) or contains_raw(x) for k, x in v)
    return False


def contains_negative(value: TLAValue) -> bool:
    t, v = value.get("t"), value.get("v")
    if t == "int":
        return v < 0
    if t in ("set", "seq"):
        return any(contains_negative(x) for x in v)
    if t == "record":
        return any(contains_negative(x) for _, x in v)
    if t == "fn":
        return any(contains_negative(k) or contains_negative(x) for k, x in v)
    return False


def validate_value(value: Any, path: str = "value") -> None:
    """Raise ``ValueError`` unless ``value`` is a well-formed tagged TLA+ value."""
    if not isinstance(value, dict) or set(value) != {"t", "v"}:
        raise ValueError(f"{path}: expected an object with keys 't' and 'v'")
    t, v = value["t"], value["v"]
    if t == "int":
        if not isinstance(v, int) or isinstance(v, bool):
            raise ValueError(f"{path}: int value must be an integer")
    elif t == "bool":
        if not isinstance(v, bool):
            raise ValueError(f"{path}: bool value must be true/false")
    elif t in ("str", "raw"):
        if not isinstance(v, str) or (t == "raw" and not v.strip()):
            raise ValueError(f"{path}: {t} value must be a (non-empty for raw) string")
    elif t == "model":
        if not isinstance(v, str) or not _IDENT_RE.match(v) or v in RESERVED_WORDS:
            raise ValueError(f"{path}: model value must be an identifier")
    elif t in ("set", "seq"):
        if not isinstance(v, list):
            raise ValueError(f"{path}: {t} value must be a list")
        for i, x in enumerate(v):
            validate_value(x, f"{path}[{i}]")
    elif t in ("record", "fn"):
        if not isinstance(v, list):
            raise ValueError(f"{path}: {t} value must be a list of pairs")
        for i, pair in enumerate(v):
            if not isinstance(pair, (list, tuple)) or len(pair) != 2:
                raise ValueError(f"{path}[{i}]: expected a [key, value] pair")
            if t == "record":
                if not isinstance(pair[0], str) or not pair[0]:
                    raise ValueError(f"{path}[{i}]: record field must be a non-empty string")
            else:
                validate_value(pair[0], f"{path}[{i}].key")
            validate_value(pair[1], f"{path}[{i}].value")
    else:
        raise ValueError(f"{path}: unknown value tag {t!r}")


def canonical_value(value: TLAValue) -> TLAValue:
    """Order-independent normal form of a tagged value (for identity/equality).

    TLC prints record fields, set elements and function domains in an order that
    depends on its internal symbol table (which changes with the root module), so
    the same value can print differently in two runs.  Record fields are sorted by
    name, set elements and function pairs by their canonical JSON.
    """
    import json

    def key(v: Any) -> str:
        return json.dumps(v, sort_keys=True, ensure_ascii=False, separators=(",", ":"))

    t, v = value.get("t"), value.get("v")
    if t == "seq":
        return {"t": t, "v": [canonical_value(x) for x in v]}
    if t == "set":
        return {"t": t, "v": sorted((canonical_value(x) for x in v), key=key)}
    if t == "record":
        return {"t": t, "v": sorted(([n, canonical_value(x)] for n, x in v), key=lambda p: p[0])}
    if t == "fn":
        return {"t": t, "v": sorted(([canonical_value(k), canonical_value(x)] for k, x in v), key=key)}
    return dict(value)


def canonical_state(values: dict[str, TLAValue]) -> dict[str, TLAValue]:
    return {k: canonical_value(values[k]) for k in sorted(values)}
