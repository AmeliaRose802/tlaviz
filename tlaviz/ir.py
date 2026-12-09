"""Intermediate representation (IR) shared by every tlaviz component.

This module is the *contract* between the parser/analyzer (``tlaviz.sany`` /
``tlaviz.analyze``), the renderers (``tlaviz.render_md`` / ``tlaviz.mermaid``),
the model checker integration (``tlaviz.tlc``) and the web server
(``tlaviz.server``).  Everything here is plain data: dataclasses that serialize
to JSON via :func:`to_jsonable`.

Conventions
-----------
* Line/column numbers are 1-based and inclusive, exactly as reported by SANY.
* All lists that are semantically sets are **sorted** so output is
  deterministic (byte-identical across runs).
* ``source`` fields are verbatim slices of the original file - never
  re-printed - so what the user reads is exactly what TLC checks.
* Analysis facts are *conservative*.  When the analyzer cannot be sure (e.g. a
  variable is primed inside a higher-order operator argument), it must say so
  through the ``uncertain`` flags rather than guess.
"""

from __future__ import annotations

import dataclasses
import enum
from dataclasses import dataclass, field
from typing import Any


class Level(enum.IntEnum):
    """SANY expression level."""

    CONSTANT = 0
    STATE = 1
    ACTION = 2
    TEMPORAL = 3

    @property
    def label(self) -> str:
        return self.name.lower()


@dataclass(frozen=True)
class Loc:
    file: str  # module name as reported by SANY (e.g. "DieHard")
    line: int
    col: int
    end_line: int
    end_col: int


@dataclass
class Diagnostic:
    severity: str  # "error" | "warning" | "info"
    message: str
    file: str | None = None  # path or module name when known
    line: int | None = None
    col: int | None = None
    source: str = "sany"  # "sany" | "tlc" | "pcal" | "tlaviz"


@dataclass
class Param:
    name: str
    arity: int = 0  # > 0 for higher-order operator parameters, e.g. F(_, _)


@dataclass
class Constant:
    name: str
    loc: Loc
    arity: int = 0
    doc: str | None = None


@dataclass
class Variable:
    name: str
    loc: Loc
    doc: str | None = None
    # ``\* @tlaviz owner: <Name>`` in the variable's comment (or the comment above its
    # VARIABLES declaration): who owns it in design pictures ("none" = shared state).
    # Author-written, not verified.
    owner_annotation: str | None = None


@dataclass
class Definition:
    """A user-defined operator ``Name(params) == body`` (also function defs ``f[x \\in S] == ...``)."""

    name: str
    loc: Loc
    level: Level
    params: list[Param] = field(default_factory=list)
    source: str = ""  # verbatim full definition text
    body_source: str = ""  # verbatim body text (after ``==``)
    doc: str | None = None  # attached comment, comment markers stripped
    local: bool = False
    recursive: bool = False
    is_function: bool = False  # defined as f[x \in S] == ...
    calls: list[str] = field(default_factory=list)  # user-defined operators referenced directly (sorted)
    vars_read: list[str] = field(default_factory=list)  # variables referenced unprimed, transitively (sorted)
    vars_primed: list[str] = field(default_factory=list)  # variables that may be modified (primed, not merely UNCHANGED), transitively
    vars_unchanged: list[str] = field(default_factory=list)  # variables asserted UNCHANGED (in every path)
    uncertain: bool = False  # analysis could not fully resolve variable usage
    roles: list[str] = field(default_factory=list)  # see ROLE_* constants below
    # Author-written step label from a ``\* @tlaviz: <template>`` comment attached to the
    # definition (same attachment rules as ``doc``; the line is not part of ``doc``).
    # Placeholders ``{name}`` / ``{name.field}`` name a parameter or a variable bound by an
    # \E around the action's call in Next; templates with other names are dropped.
    label_template: str | None = None
    # ``\* @tlaviz actor: <Name>`` attached like ``doc``: who performs this action in design
    # pictures ("none" = the environment).  Author-written, not verified.
    actor_annotation: str | None = None


ROLE_INIT = "init"
ROLE_NEXT = "next"
ROLE_SPEC = "spec"
ROLE_INVARIANT = "invariant"
ROLE_TYPE_INVARIANT = "type_invariant"
ROLE_PROPERTY = "property"
ROLE_FAIRNESS = "fairness"
ROLE_CONSTRAINT = "constraint"
ROLE_ACTION_CONSTRAINT = "action_constraint"
ROLE_ACTION = "action"  # operator called as a sub-action in the Next tree (leaf-level action)
ROLE_ACTION_GROUP = "action_group"  # called in the Next tree; body is a pure choice (\/, \E) among other actions
ROLE_ACTION_FRAGMENT = "action_fragment"  # action-level operator used only inside an action (e.g. a conjunct), not a Next-tree choice
ROLE_VARS_TUPLE = "vars_tuple"  # e.g. vars == <<x, y>>
ROLE_HELPER = "helper"


@dataclass
class Instance:
    module: str
    loc: Loc
    name: str | None = None  # "M" in  M == INSTANCE Foo  (None for bare INSTANCE)
    params: list[Param] = field(default_factory=list)
    substitutions: dict[str, str] = field(default_factory=dict)  # param -> verbatim expr text
    local: bool = False
    source: str = ""


@dataclass
class Assumption:
    loc: Loc
    source: str
    name: str | None = None
    doc: str | None = None  # comment directly above the ASSUME / AXIOM (same rules as Definition.doc)


@dataclass
class Theorem:
    loc: Loc
    source: str
    name: str | None = None
    kind: str = "THEOREM"  # THEOREM | LEMMA | PROPOSITION | COROLLARY
    doc: str | None = None  # comment directly above the statement (same rules as Definition.doc)


@dataclass
class ActionNode:
    """Decomposition tree of the next-state relation (or any action).

    kind:
      * ``or``      - disjunction; ``children`` are the alternatives
      * ``and``     - conjunction that itself contains disjunctions worth showing
      * ``exists``  - ``\\E bounds : child``; ``bounds`` holds the verbatim bound text
      * ``call``    - application of a user-defined action ``name(args)``; ``children``
                      holds the expansion of its body (empty if not expanded / cyclic)
      * ``leaf``    - any other formula; ``text`` holds the verbatim source
    """

    kind: str
    text: str = ""
    name: str | None = None
    args: list[str] = field(default_factory=list)
    bounds: str | None = None
    loc: Loc | None = None
    children: list[ActionNode] = field(default_factory=list)
    vars_primed: list[str] = field(default_factory=list)
    vars_unchanged: list[str] = field(default_factory=list)
    vars_read: list[str] = field(default_factory=list)
    uncertain: bool = False


@dataclass
class Transition:
    source: str
    target: str
    action: str


@dataclass
class StateMachine:
    """A control-state machine detected over a variable compared to literal values.

    Detected when actions are guarded by ``v = "A"`` (or ``v[self] = "A"``) and set
    ``v' = "B"`` (or ``v' = [v EXCEPT ![self] = "B"]``).  PlusCal ``pc`` is the
    canonical example.  ``complete`` is False if any action touching ``variable``
    could not be resolved to concrete literal states.
    """

    variable: str
    indexed: bool
    states: list[str]
    transitions: list[Transition]
    initial: list[str] = field(default_factory=list)
    terminal: list[str] = field(default_factory=list)
    complete: bool = True
    unresolved_actions: list[str] = field(default_factory=list)


@dataclass
class ModelConfig:
    """Parsed TLC ``.cfg`` model configuration."""

    path: str | None = None
    init: str | None = None
    next: str | None = None
    specification: str | None = None
    invariants: list[str] = field(default_factory=list)
    properties: list[str] = field(default_factory=list)
    constants: dict[str, str] = field(default_factory=dict)  # NAME -> verbatim value text ("{a, b}", "3", "a" ...)
    model_values: list[str] = field(default_factory=list)  # names that are model values
    overrides: dict[str, str] = field(default_factory=dict)  # NAME <- Def
    constraints: list[str] = field(default_factory=list)
    action_constraints: list[str] = field(default_factory=list)
    symmetry: str | None = None
    view: str | None = None
    check_deadlock: bool = True
    alias: str | None = None
    postcondition: str | None = None


@dataclass
class PlusCalInfo:
    algorithm: str
    fair: bool = False
    processes: list[str] = field(default_factory=list)
    fair_processes: list[str] = field(default_factory=list)  # "p" for `fair process p`, "p (strong)" for `fair+`
    labels: list[str] = field(default_factory=list)
    loc_line: int | None = None
    translated: bool = False  # \* BEGIN TRANSLATION block present


@dataclass
class ModuleIR:
    name: str
    path: str | None  # filesystem path when known
    doc: str | None = None  # module header comment
    extends: list[str] = field(default_factory=list)
    instances: list[Instance] = field(default_factory=list)
    constants: list[Constant] = field(default_factory=list)
    variables: list[Variable] = field(default_factory=list)
    definitions: list[Definition] = field(default_factory=list)  # in source order
    assumptions: list[Assumption] = field(default_factory=list)
    theorems: list[Theorem] = field(default_factory=list)
    pluscal: PlusCalInfo | None = None
    is_standard: bool = False
    # Section comments: a comment block separated by a blank line from the code below it
    # titles a group, not a definition: (first line, text, names of the definitions that
    # follow it, up to the next section comment or the next definition with its own comment).
    sections: list[tuple[int, str, list[str]]] = field(default_factory=list)


@dataclass
class SpecIR:
    root: str  # root module name
    modules: dict[str, ModuleIR] = field(default_factory=dict)  # user modules (standard modules excluded)
    standard_modules: list[str] = field(default_factory=list)  # e.g. ["Naturals", "Sequences"]
    module_edges: list[tuple[str, str, str]] = field(default_factory=list)  # (from, to, "extends"|"instance")
    model: ModelConfig | None = None
    next_tree: ActionNode | None = None
    state_machines: list[StateMachine] = field(default_factory=list)
    diagnostics: list[Diagnostic] = field(default_factory=list)
    ok: bool = True  # False when SANY reported errors

    @property
    def root_module(self) -> ModuleIR | None:
        return self.modules.get(self.root)


def to_jsonable(obj: Any) -> Any:
    """Convert IR objects into JSON-serializable data (deterministic)."""
    if dataclasses.is_dataclass(obj) and not isinstance(obj, type):
        return {f.name: to_jsonable(getattr(obj, f.name)) for f in dataclasses.fields(obj)}
    if isinstance(obj, enum.IntEnum):
        return obj.name.lower()
    if isinstance(obj, dict):
        return {str(k): to_jsonable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [to_jsonable(v) for v in obj]
    return obj
