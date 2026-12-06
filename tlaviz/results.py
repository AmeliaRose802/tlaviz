r"""Model-checking result types (contract between ``tlaviz.tlc`` and renderers/server).

TLA+ values coming out of TLC are converted to a tagged JSON form so the UI and
renderers never have to re-parse TLC's textual value syntax:

    {"t": "int", "v": 3}
    {"t": "bool", "v": true}
    {"t": "str", "v": "hello"}
    {"t": "model", "v": "p1"}                       # model value
    {"t": "set", "v": [<value>, ...]}               # in TLC's printed order
    {"t": "seq", "v": [<value>, ...]}               # <<a, b>> tuples / sequences
    {"t": "record", "v": [[field, <value>], ...]}   # [a |-> 1, b |-> 2], field order preserved
    {"t": "fn", "v": [[<key>, <value>], ...]}       # (k1 :> v1 @@ k2 :> v2) / [x \in S |-> ...]
    {"t": "raw", "v": "<text TLC printed>"}         # anything we could not parse - never guessed

Every parsed value also round-trips: ``format_value(parse_value(text))`` must be
a valid TLA+ expression denoting the same value.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

TLAValue = dict[str, Any]


@dataclass
class TraceState:
    index: int  # 1-based position in the behavior as printed by TLC
    action: str | None  # action name; None for the initial state
    action_loc: str | None = None  # e.g. "line 8, col 12 to line 8, col 37 of module DieHard"
    values: dict[str, TLAValue] = field(default_factory=dict)  # variable -> value (sorted by variable)
    raw: str = ""  # verbatim TLC text of the state
    kind: str = "state"  # "state" | "stuttering" | "back_to_state"
    back_to: int | None = None  # for lasso traces: index of the state the behavior loops back to
    changed: list[str] = field(default_factory=list)  # variables that differ from the previous state
    # values bound for this step (action parameters / \E-bound names), e.g.
    # [{"client": c1, "operation": [...]}]; several entries when more than one
    # binding produces exactly this step (never guessed); None = unknown
    args: list[dict[str, TLAValue]] | None = None


@dataclass
class TLCStats:
    generated: int | None = None
    distinct: int | None = None
    left_on_queue: int | None = None
    depth: int | None = None
    duration_ms: int | None = None


@dataclass
class CoverageItem:
    action: str
    loc: str
    distinct: int | None = None
    found: int | None = None
    kind: str = "action"  # "action" (TLC message 2772) | "init" (2773)


@dataclass
class TLCResult:
    # "ok" | "invariant_violated" | "property_violated" | "deadlock" |
    # "assumption_failed" | "error" | "parse_error" | "cancelled" | "timeout"
    # | "not_found" (only from tlaviz.review.witness: the action can never happen)
    status: str
    summary: str = ""  # one-line human readable summary
    violated: str | None = None  # name of violated invariant/property when known
    trace: list[TraceState] = field(default_factory=list)
    stats: TLCStats = field(default_factory=TLCStats)
    coverage: list[CoverageItem] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)  # verbatim TLC error message bodies
    output: str = ""  # full raw TLC output
    exit_code: int | None = None
    command: list[str] = field(default_factory=list)


@dataclass
class GraphNode:
    id: str
    values: dict[str, TLAValue]
    label: str  # verbatim TLC label ("/\\ x = 1\n/\\ y = 2")
    initial: bool = False


@dataclass
class GraphEdge:
    source: str
    target: str
    action: str | None
    args: dict[str, TLAValue] | None = None  # bindings of the step, when computed


@dataclass
class StateGraph:
    nodes: list[GraphNode] = field(default_factory=list)
    edges: list[GraphEdge] = field(default_factory=list)
    complete: bool = True  # False if exploration was truncated by a limit
    result: TLCResult | None = None
