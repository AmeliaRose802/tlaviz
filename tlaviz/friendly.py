"""Friendly, developer-familiar display of TLA+ values (single source of truth).

TLC prints values in TLA+ notation (``<<>>``, ``(c1 :> 0 @@ c2 :> 1)``, ``{}``) which
looks like math to most engineers.  This module shows the same values the way a
Java / Rust / Python developer would expect, without losing any structure:

==================  =============================  ==================
TLA+ (TLC)          friendly                       type
==================  =============================  ==================
``3``               ``3``                          ``number``
``TRUE``            ``true``                       ``boolean``
``"abc"``           ``"abc"`` (JSON escapes)        ``string``
``c1`` (model val)  ``c1``                         set name or ``name``
``<<>>``            ``empty list``                 ``List<?>``
``<<1, 2>>``        ``[1, 2]``                     ``List<number>``
``{}``              ``empty set``                  ``Set<?>``
``{a, b}``          ``{a, b}``                     ``Set<name>``
``[a |-> 1]``       ``{ a: 1 }``                   ``record``
``(c1 :> 0)``       ``c1 → 0`` (top level)         ``Map<name, number>``
``(c1 :> 0 @@ …)``  ``{ c1 → 0, c2 → 1 }``         ``Map<name, number>``
``[type |-> "Get",  ``Get { key: k1 }``             ``record``
key |-> k1]``
==================  =============================  ==================

Records with a string discriminator field (``type``, ``kind``, ``op``, ``tag`` or
``variant``, first found in that order, value an identifier-like string) are shown like
an enum variant; with no other fields just the name (``Get``).

A function with a single entry is written ``k → v`` only at the top level; nested
inside another value it keeps its braces (``{ k → v }``) so the meaning is never
ambiguous.  Truncation (``max_len``) only ever drops whole elements of the
outermost collection and says how many: ``[1, 2, … (+3 more)]``.

The same rules are implemented in the web UI (JavaScript); both are tested against
``tests/fixtures/friendly_cases.json``.
"""

from __future__ import annotations

import json
import re
from typing import Any

MODEL_VALUE_HINT = "a named value from the model setup (like an enum constant)"

LEGEND = ("`[a, b]` is a list · `{a, b}` is a set (no order, no duplicates) · `{ k → v }` is a map "
          "(dictionary) · `{ field: value }` is a record (struct/object) · a bare name like `c1` is "
          + MODEL_VALUE_HINT)


def _tag(v: Any) -> tuple[str | None, Any]:
    if isinstance(v, dict) and "t" in v:
        return v["t"], v.get("v")
    return None, v


def _string(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


# A record whose field with one of these names holds a string is shown like an enum
# variant: [type |-> "Get", key |-> k1]  ->  Get { key: k1 }   (first name found wins).
DISCRIMINATORS = ("type", "kind", "op", "tag", "variant")
_VARIANT_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*$")


def _variant(fields: list) -> tuple[str, list] | None:
    """(variant name, remaining fields) when a record is a tagged variant, else None."""
    names = [k for k, _ in fields]
    for d in DISCRIMINATORS:
        if d in names:
            t, x = _tag(fields[names.index(d)][1])
            if t == "str" and _VARIANT_NAME.match(str(x)):
                return str(x), [f for f in fields if f[0] != d]
            return None
    return None


def _items(v: Any, ctx: dict | None) -> tuple[str, list[str], str, str, str] | None:
    """(kind, rendered elements, open, close, text when empty) for collections; None for scalars."""
    t, x = _tag(v)
    if t == "seq":
        return "list", [_fmt(e, ctx, nested=True) for e in x], "[", "]", "empty list"
    if t == "set":
        return "set", [_fmt(e, ctx, nested=True) for e in x], "{", "}", "empty set"
    if t == "record":
        var = _variant(x)
        if var is not None:
            name, rest = var
            return "variant", [f"{k}: {_fmt(e, ctx, nested=True)}" for k, e in rest], name + " { ", " }", name
        return "record", [f"{k}: {_fmt(e, ctx, nested=True)}" for k, e in x], "{ ", " }", "empty record"
    if t == "fn":
        return ("map", [f"{_fmt(k, ctx, nested=True)} → {_fmt(e, ctx, nested=True)}" for k, e in x],
                "{ ", " }", "empty map")
    return None


def _fmt(v: Any, ctx: dict | None, *, nested: bool) -> str:
    t, x = _tag(v)
    if t is None:
        return str(v)
    if t == "int":
        return str(x)
    if t == "bool":
        return "true" if x else "false"
    if t == "str":
        return _string(str(x))
    if t in ("model", "raw"):
        return str(x)
    coll = _items(v, ctx)
    if coll is None:
        return str(x)
    kind, elems, op, cl, empty = coll
    if not elems:
        return empty
    if kind == "map" and len(elems) == 1 and not nested:
        return elems[0]
    return op + ", ".join(elems) + cl


def friendly_value(v: Any, *, ctx: dict | None = None, max_len: int | None = None) -> str:
    """One-line friendly text for a tagged TLA+ value (see module docs)."""
    text = _fmt(v, ctx, nested=False)
    if max_len is None or len(text) <= max_len:
        return text
    coll = _items(v, ctx)
    if coll is None:
        return text  # a single token (number, string, name) is never cut
    kind, elems, op, cl, _empty = coll
    if len(elems) <= 1:
        return text  # nothing to drop without losing meaning
    kept: list[str] = []
    for i, e in enumerate(elems):
        rest = len(elems) - i - 1
        candidate = op + ", ".join(kept + [e]) + (f", … (+{rest} more)" if rest else "") + cl
        if len(candidate) > max_len:
            break
        kept.append(e)
    rest = len(elems) - len(kept)
    if rest == 0:
        return text
    return op + ", ".join(kept + [f"… (+{rest} more)"]) + cl


def _unify(a: str, b: str) -> str:
    if a == b:
        return a
    for x, y in ((a, b), (b, a)):  # "List<?>" unifies with "List<number>"
        if "?" in x and re.fullmatch(re.escape(x).replace(r"\?", ".+"), y):
            return y
    return "any"


def _unify_all(types: list[str]) -> str:
    if not types:
        return "?"
    out = types[0]
    for t in types[1:]:
        out = _unify(out, t)
    return out


def friendly_type(v: Any, *, ctx: dict | None = None) -> str:
    """Developer-style type of a value: ``number``, ``List<string>``, ``Map<Clients, number>`` ..."""
    t, x = _tag(v)
    if t == "int":
        return "number"
    if t == "bool":
        return "boolean"
    if t == "str":
        return "string"
    if t == "model":
        return (ctx or {}).get(str(x), "name")
    if t == "seq":
        return f"List<{_unify_all([friendly_type(e, ctx=ctx) for e in x])}>"
    if t == "set":
        return f"Set<{_unify_all([friendly_type(e, ctx=ctx) for e in x])}>"
    if t == "record":
        return "record"
    if t == "fn":
        keys = _unify_all([friendly_type(k, ctx=ctx) for k, _ in x])
        vals = _unify_all([friendly_type(e, ctx=ctx) for _, e in x])
        return f"Map<{keys}, {vals}>"
    return "any"


_SET_LITERAL = re.compile(r"^\{\s*([A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*)?\s*\}$")


def model_value_sets(spec: Any) -> dict[str, str]:
    """Map each model value to the constant set it belongs to, from the model configuration
    (e.g. ``Clients = {c1, c2}`` → ``{"c1": "Clients", "c2": "Clients"}``).  A value listed
    in several sets maps to the alphabetically first set name."""
    model = getattr(spec, "model", None)
    if model is None:
        return {}
    out: dict[str, str] = {}
    for name in sorted(model.constants):
        m = _SET_LITERAL.match(model.constants[name].strip())
        if not m or not m.group(1):
            continue
        for member in (x.strip() for x in m.group(1).split(",")):
            out.setdefault(member, name)
    return out


def parse_and_friendly(text: str, *, ctx: dict | None = None, max_len: int | None = None) -> str:
    """Friendly form of a value given as TLC text (falls back to the text itself)."""
    try:
        from tlaviz.tlc_values import parse_value

        v = parse_value(text)
    except Exception:
        return text
    if isinstance(v, dict) and v.get("t") == "raw":
        return text
    return friendly_value(v, ctx=ctx, max_len=max_len)


# ---------------------------------------------------------------------------
# Step labels
# ---------------------------------------------------------------------------

_PLACEHOLDER = re.compile(r"\{([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)\}")


def _lookup(args: dict, path: str) -> Any:
    """Resolve ``name`` or ``name.field.sub`` in ``args``; raises KeyError when impossible."""
    parts = path.split(".")
    value = args[parts[0]]
    for field in parts[1:]:
        t, x = _tag(value)
        if t != "record":
            raise KeyError(path)
        fields = dict((k, e) for k, e in x)
        if field not in fields:
            raise KeyError(path)
        value = fields[field]
    return value


def _template_text(value: Any) -> str:
    t, x = _tag(value)
    if t == "str":
        return str(x)  # strings read naturally inside a sentence: no quotes
    return friendly_value(value)


def describe_step(action: str, args: dict | None, *, ctx: dict | None = None, template: str | None = None) -> str:
    """Deterministic one-line label for a step ``action(args)``.

    ``args`` maps parameter names (in order) to tagged values; ``ctx`` maps model values to
    the constant set they belong to (:func:`model_value_sets`).  With an author ``template``
    (``"{c} issues a {op.type} request for {op.key}"``) every placeholder is filled with a
    friendly value (strings unquoted); if any placeholder cannot be resolved the default
    format is used instead - never a partially filled template.  Default:
    ``c1 · Issue · op = Get { key: k1 }`` - the first argument is shown bare when it is a
    model value that belongs to a constant set of the model (a participant such as a client).
    """
    args = dict(args or {})
    if template:
        try:
            return _PLACEHOLDER.sub(lambda m: _template_text(_lookup(args, m.group(1))), template)
        except KeyError:
            pass
    items = list(args.items())
    parts: list[str] = []
    if items:
        name, first = items[0]
        t, x = _tag(first)
        if t == "model" and (ctx is None or str(x) in ctx):
            parts.append(str(x))
            items = items[1:]
    parts.append(action)
    if items:
        parts.append(", ".join(f"{k} = {friendly_value(v)}" for k, v in items))
    return " · ".join(parts)
