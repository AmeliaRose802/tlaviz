"""Review-mode contract: plain-English rendering and trust findings.

Audience: software engineers with NO TLA+ knowledge reviewing an (often
AI-generated) spec.  They need to answer, quickly and reliably:

1. What does this model represent - does it match the design I had in mind?
2. Which invariants does it claim, are they actually checked, and are they
   meaningful (not vacuous / not missing important things)?

Everything here is deterministic.  English text is produced by fixed rules over
the SANY semantic tree; when a construct has no rule, the verbatim TLA+ is
shown instead (``Prose.fallback = True``) - we never paraphrase loosely.

Inline markup used in ``Prose.text`` and ``Finding.detail`` (renderers turn
these into links / chips; plain-text consumers can strip the braces):

    {{def:Name}}     a user definition         {{var:name}}    a state variable
    {{const:Name}}   a declared constant       {{action:Name}} an action
    `code`           verbatim TLA+ / a literal value
    {{path:<kind>:<name>|<text>}}
                     an access path into a value, shown as ONE unit: <kind> is var | const |
                     def | bound (a quantifier / parameter / LAMBDA name), <name> the base
                     identifier, <text> the compact TLA+ path without spaces, e.g.
                     {{path:var:nextSeq|nextSeq[client]}}, {{path:var:executionLog|executionLog[i].client}},
                     {{path:var:current|current[c].op.key}}, {{path:bound:m|m.seq}}.
                     Emitted for f[a], f[a][b], r.x and chains of them when every index is an
                     identifier, a number / string literal or itself such a path (otherwise the
                     parts are written separately).  <text> never contains "|" or "}}".
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from .ir import Loc
from .results import TLCResult, TraceState


@dataclass
class Prose:
    """A node of a plain-English explanation tree.

    ``text`` is one sentence/phrase.  ``children`` are sub-points (rendered as a
    nested bullet list), e.g. text="All of the following hold:" with one child
    per conjunct.  ``tla`` is the verbatim source this node explains so UIs can
    show "TLA+" on hover/toggle; ``fallback`` is True when no English rule
    applied and ``text`` simply contains the code.
    """

    text: str
    children: list[Prose] = field(default_factory=list)
    tla: str = ""
    loc: Loc | None = None
    fallback: bool = False
    # Logical role of this node so renderers can lay it out unambiguously (if/then blocks, and/or lists):
    #   "if" (children = [condition, consequence], consequence node has role "then"), "then", "else",
    #   "all" (every child must hold), "any" (at least one child holds), "forall", "exists", "not",
    #   "case", "let", "doc" (the author's comment about the parent, unverified - e.g. the last child
    #   of an assumption in ProofReport.assumptions), or None for a plain sentence.
    role: str | None = None


@dataclass
class Effect:
    variable: str
    prose: Prose  # e.g. "{{var:small}} becomes `3`"
    tla: str = ""


@dataclass
class ActionSummary:
    """When/Then view of one action (a leaf of the next-state relation)."""

    name: str
    params: list[str] = field(default_factory=list)
    # "for some {{var:q}} in {{var:configReplies}}" - from enclosing \E in Next and parameters
    quantifiers: list[Prose] = field(default_factory=list)
    when: list[Prose] = field(default_factory=list)  # preconditions (conjuncts without primes)
    then: list[Effect] = field(default_factory=list)  # one per modified variable when resolvable
    other: list[Prose] = field(default_factory=list)  # conjuncts mixing guards/effects that we couldn't split
    unchanged: list[str] = field(default_factory=list)
    summary: Prose | None = None  # one-line description (doc comment first sentence if any, else generated)
    uncertain: bool = False


@dataclass
class VariableSummary:
    name: str
    type_prose: Prose | None = None  # from the type invariant, e.g. "a function from {{const:Groups}} to natural numbers"
    # Developer-style type tag from the type invariant, e.g. "Map<Clients, number>", "Set<{client, seq, result}>",
    # "List<string>", "number (0..5)", "boolean".  None when the spec declares no type for the variable.
    type_tag: str | None = None
    initial: Prose | None = None  # from Init, e.g. "starts as `0` for every group"
    doc: str | None = None
    modified_by: list[str] = field(default_factory=list)
    constrained_by: list[str] = field(default_factory=list)  # invariants (other than the type invariant) that mention it


@dataclass
class Finding:
    id: str  # stable id, e.g. "unchecked-invariant:NoStaleReads"
    severity: str  # "error" | "warning" | "info" | "ok"
    category: str  # "invariants" | "actions" | "model" | "liveness" | "analysis"
    title: str  # short, plain English, no TLA jargon
    detail: str = ""  # longer explanation (inline markup allowed)
    subjects: list[str] = field(default_factory=list)  # definition / variable names involved
    evidence: dict[str, Any] = field(default_factory=dict)


@dataclass
class VacuityResult:
    invariant: str
    antecedent_tla: str  # verbatim A of  A => B  (possibly under \A)
    reachable: bool | None  # None = could not determine (TLC error / timeout)
    witness: list[TraceState] = field(default_factory=list)  # trace reaching a state where A holds
    note: str = ""
    states_true: int | None = None  # in how many reachable states A holds (None = unknown)
    states_total: int | None = None


@dataclass
class ConjunctStatus:
    """Result of evaluating one conjunct of a violated invariant in the failing state."""

    tla: str
    prose: Prose | None
    holds: bool | None  # None = evaluation error


@dataclass
class ProofObligation:
    """One TLAPS proof obligation, as reported by ``tlapm --toolbox 0 0``."""

    id: int
    loc: Loc | None
    status: str  # "proved" | "failed" | "omitted" | "trivial" | "unknown" (tlapm's own words where possible)
    prover: str | None = None
    step: str | None = None  # proof step label (e.g. "<1>3") or theorem/lemma name containing the obligation
    message: str = ""  # failure text from tlapm, verbatim


@dataclass
class ProofStep:
    """Static outline of a structured TLAPS proof (from the SANY tree)."""

    label: str  # "<1>1", "QED", "SUFFICES", or "" for a leaf BY/OBVIOUS/OMITTED proof
    kind: str  # "step" | "case" | "suffices" | "pick" | "have" | "take" | "witness" | "qed" | "by" | "obvious" | "omitted"
    statement: Prose | None = None  # English of the step assertion
    tla: str = ""
    loc: Loc | None = None
    uses: list[str] = field(default_factory=list)  # facts cited after BY (lemma names, step labels, PTL ...)
    defs: list[str] = field(default_factory=list)  # definitions expanded with DEF
    children: list[ProofStep] = field(default_factory=list)
    status: str | None = None  # aggregated obligation status for this step when tlapm ran


@dataclass
class TheoremSummary:
    name: str | None
    kind: str  # THEOREM | LEMMA | PROPOSITION | COROLLARY
    module: str
    loc: Loc | None
    statement: Prose | None  # plain English, e.g. "Every behavior allowed by Spec always satisfies NoDataLost"
    tla: str = ""
    # Recognised shape of the statement (None when not one of these):
    #   "spec_implies_always": Spec => []Inv     "init_implies": Init => Inv
    #   "inductive_step": Inv /\ [Next]_v => Inv'   "implication": A => B
    shape: str | None = None
    spec_name: str | None = None  # Spec in  Spec => []Inv
    invariant_name: str | None = None  # Inv in  Spec => []Inv  /  the inductive invariant
    proof: ProofStep | None = None
    has_proof: bool = False
    omitted: bool = False  # PROOF OMITTED / OMITTED anywhere inside
    status: str | None = None  # "proved" | "failed" | "partial" | "omitted" | "not_run" | "unknown"
    doc: str | None = None  # the author's comment above the statement (unverified)


@dataclass
class ProofReport:
    module: str
    path: str | None
    theorems: list[TheoremSummary] = field(default_factory=list)
    assumptions: list[Prose] = field(default_factory=list)  # every ASSUME/AXIOM the proofs may rely on, in English
    axioms: list[str] = field(default_factory=list)  # names/verbatim of AXIOM declarations
    inductive_invariants: list[str] = field(default_factory=list)  # e.g. ["IndInv"]
    obligations: list[ProofObligation] = field(default_factory=list)
    tlapm_ran: bool = False
    tlapm_summary: str = ""  # verbatim final line, e.g. "All 29 obligations proved."
    tlapm_version: str | None = None
    tlapm_output: str = ""
    # Overall verdict of the tlapm run (tlaviz.tlaps): "proved" ONLY if tlapm exited
    # normally, nothing failed/omitted/missing and it printed "All N obligations proved."
    # Otherwise "failed" | "incomplete" (omitted/missing steps) | "error" | "timeout" |
    # "cancelled" | "not_run".
    tlapm_status: str | None = None
    tlapm_exit_code: int | None = None


@dataclass
class InductivenessResult:
    """Is ``invariant`` inductive for the model's constants (checked with TLC)?

    Method: start from EVERY state satisfying the type invariant and
    ``invariant`` (reachable or not), take one step of Next, check
    ``invariant`` still holds.  inductive=False comes with a counterexample to
    induction (CTI): ``cti`` = [before, after] states.
    """

    invariant: str
    inductive: bool | None  # None = could not determine (type invariant not enumerable, timeout ...)
    cti: list[TraceState] = field(default_factory=list)
    cti_action: str | None = None
    states_checked: int | None = None
    note: str = ""


@dataclass
class MutationResult:
    """A deliberately planted bug and whether the model's checks notice it."""

    kind: str  # "drop_guard" | "drop_action"
    action: str
    description: Prose  # e.g. "Remove the condition 'phase = \"serving\"' from Write"
    tla: str = ""  # the removed text, verbatim
    caught: bool | None = None  # None = run did not complete
    caught_by: str | None = None  # name of the invariant/property that failed
    trace: list[TraceState] = field(default_factory=list)
    note: str = ""


@dataclass
class TrustQuestion:
    """One question of the reviewer's trust checklist, answered from evidence."""

    id: str  # "claim" | "finished" | "vacuity" | "meaning" | "proof" | "model_vs_code" | "fairness"
    question: str  # e.g. "Did the check actually finish?"
    verdict: str  # "ok" | "warning" | "error" | "unknown" | "info"
    answer: str  # plain English with inline markup
    finding_ids: list[str] = field(default_factory=list)


@dataclass
class ReviewReport:
    spec_path: str
    cfg_path: str | None
    findings: list[Finding] = field(default_factory=list)  # sorted: severity, category, id
    tlc: TLCResult | None = None  # full model-check run (with coverage)
    # action -> number of steps (transitions) TLC took with that action over all
    # explored states, including steps to already-known states and self-loops (TLC
    # coverage "found" column, not "distinct").  0 = the action is not enabled in
    # any reachable state (only reported when the exploration was exhaustive);
    # None = unknown.
    action_coverage: dict[str, int | None] = field(default_factory=dict)
    vacuity: list[VacuityResult] = field(default_factory=list)
    violation_explanation: list[ConjunctStatus] = field(default_factory=list)
    scope: list[Prose] = field(default_factory=list)  # "checked with 2 groups (g1, g2), 1 shard ..."
    proofs: list[ProofReport] = field(default_factory=list)  # proof modules found for this spec (static + tlapm)
    inductiveness: list[InductivenessResult] = field(default_factory=list)
    mutations: list[MutationResult] = field(default_factory=list)
    trust: list[TrustQuestion] = field(default_factory=list)
    # refinement claims of this model ("behaves like a simpler spec"), with step correspondence
    refinements: list[Refinement] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Design visualization (the "whiteboard picture" of the model)
# ---------------------------------------------------------------------------


@dataclass
class Actor:
    """A kind of participant: a constant set used as a function domain or quantifier domain
    (e.g. ``Clients``).  ``members`` are its values in the checked model (e.g. ["c1", "c2"])."""

    name: str
    members: list[str] = field(default_factory=list)
    evidence: str = ""  # why this is an actor, e.g. "nextSeq \in [Clients -> ...] in TypeOK"


@dataclass
class StatePiece:
    variable: str
    owner: str | None = None  # actor name when the variable is a function over that actor set
    type_prose: Prose | None = None
    checked_by: list[str] = field(default_factory=list)  # non-type invariants/properties that read it
    modified_by: list[str] = field(default_factory=list)
    read_by: list[str] = field(default_factory=list)
    is_channel: bool = False
    # why ``owner`` is what it is: "nextSeq is a function over Clients (TypeOK)" or
    # "author annotation (unverified)" for ``\* @tlaviz owner: ...``
    owner_evidence: str = ""


@dataclass
class Channel:
    """A set-valued variable used as a message pool: steps add elements and take them out."""

    variable: str
    message_shape: Prose | None = None  # from the type invariant, e.g. "records with client, seq, op"
    fields: list[str] = field(default_factory=list)  # record field names when known
    senders: list[str] = field(default_factory=list)  # actions that add elements
    receivers: list[str] = field(default_factory=list)  # actions that pick an element (\E m \in ch) and use it
    removers: list[str] = field(default_factory=list)  # actions that remove elements
    evidence: str = ""


@dataclass
class ActionRole:
    action: str
    actor: str | None = None  # actor set whose member performs it (from the \E / parameter domain)
    actor_param: str | None = None  # bound variable naming the member, e.g. "c"
    sends: list[str] = field(default_factory=list)  # channels
    receives: list[str] = field(default_factory=list)  # channels it picks a message from
    removes: list[str] = field(default_factory=list)
    writes: list[str] = field(default_factory=list)  # non-channel variables it may modify
    reads: list[str] = field(default_factory=list)
    kind: str = "step"  # "step" | "environment" (no actor, e.g. message loss) - deterministic: no actor found
    actor_evidence: str = ""  # why ``actor``: inference evidence or "author annotation (unverified)"


@dataclass
class DesignModel:
    actors: list[Actor] = field(default_factory=list)
    state: list[StatePiece] = field(default_factory=list)
    channels: list[Channel] = field(default_factory=list)
    actions: list[ActionRole] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)  # what could not be determined, in plain English


@dataclass
class Change:
    variable: str
    key: str | None  # formatted key when the change is inside a function, e.g. "c1"
    before: Any = None  # tagged TLA value
    after: Any = None


@dataclass
class TraceEvent:
    """One step of a trace, explained in design terms (all derived from value diffs)."""

    index: int
    action: str | None
    actor_instance: str | None = None  # e.g. "c1" - only when every keyed change is under one member
    actor: str | None = None  # actor set of actor_instance
    sent: list[tuple[str, Any]] = field(default_factory=list)  # (channel, message value) added
    taken: list[tuple[str, Any]] = field(default_factory=list)  # (channel, message value) removed
    changes: list[Change] = field(default_factory=list)  # non-channel changes


@dataclass
class LifecycleEdge:
    source: str
    target: str
    actions: list[str]
    count: int = 0  # number of state-graph edges projected onto this edge


@dataclass
class Lifecycle:
    """Exact projection of the reachable state graph onto one expression (e.g. ``phase``,
    ``current[c1].hasResult``).  Nodes are the distinct formatted values."""

    expression: str
    nodes: list[str] = field(default_factory=list)
    initial: list[str] = field(default_factory=list)
    edges: list[LifecycleEdge] = field(default_factory=list)
    complete: bool = True  # False when the state graph was truncated
    states_total: int | None = None


# ---------------------------------------------------------------------------
# Refinement ("the complex system behaves like a simpler one")
# ---------------------------------------------------------------------------


@dataclass
class MappingEntry:
    """How one abstract VARIABLE or CONSTANT is computed from the implementation."""

    abstract_name: str
    kind: str  # "variable" | "constant"
    tla: str  # verbatim implementation expression (or the same name for implicit substitutions)
    implicit: bool = False  # INSTANCE substituted it by the same-named identifier
    prose: Prose | None = None  # English of the expression
    impl_variables: list[str] = field(default_factory=list)  # implementation variables it reads (transitively)


@dataclass
class StepCorrespondence:
    """How often an implementation step performs each abstract step (exact, from TLC coverage)."""

    impl_action: str
    abstract_action: str | None  # None = invisible (abstract state unchanged / stuttering)
    count: int | None = None  # number of implementation transitions; None = unknown


@dataclass
class Refinement:
    impl_module: str
    abstract_module: str
    abstract_path: str | None
    instance_name: str | None  # "Lin" in  Lin == INSTANCE LinearizableKV WITH ...
    abstract_spec: str | None  # abstract definition being refined, e.g. "Spec"
    claim_definitions: list[str] = field(default_factory=list)  # impl defs equal to Inst!Spec, e.g. ["Linearizability"]
    mapping: list[MappingEntry] = field(default_factory=list)
    checked_by_cfg: list[str] = field(default_factory=list)  # cfg files (relative) listing the claim as PROPERTY
    checked_by_theorem: list[str] = field(default_factory=list)  # theorem names stating Spec => Inst!Spec
    abstract_has_fairness: bool = False
    claim_includes_fairness: bool = False
    # Dynamic results (filled by review.py when the claim is checked by the model being reviewed):
    status: str | None = None  # "holds" | "violated" | "unchecked" | "unknown"
    correspondence: list[StepCorrespondence] = field(default_factory=list)
    abstract_actions_never_matched: list[str] = field(default_factory=list)
    abstract_variables_never_changing: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)


@dataclass
class AbstractTraceState:
    """The abstract (simple-spec) view of one implementation trace state."""

    index: int
    values: dict[str, Any] = field(default_factory=dict)  # abstract variable -> tagged value
    abstract_action: str | None = None  # abstract step taken to reach it (None = invisible / initial)
    changed: list[str] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Guarantees: "what is actually established about the system, and how strongly"
# ---------------------------------------------------------------------------

# Evidence strength, strongest first.  Every Guarantee.strength is one of these.
STRENGTH_PROVED = "proved"  # TLAPS proof covers every size (only when tlapm fully proved the needed steps)
STRENGTH_CHECKED = "checked"  # TLC explored every reachable state of at least one configuration
STRENGTH_PARTIAL = "partial"  # TLC explored only part of the state space (timeout/limit): nothing guaranteed
STRENGTH_BROKEN = "broken"  # some configuration found a violation
STRENGTH_UNCHECKED = "unchecked"  # defined but nothing checks it (or checks not run yet)
STRENGTH_ORDER = [STRENGTH_BROKEN, STRENGTH_PROVED, STRENGTH_CHECKED, STRENGTH_PARTIAL, STRENGTH_UNCHECKED]


@dataclass
class Evidence:
    kind: str  # "proof" | "model_check" | "partial_check" | "violation" | "not_run" | "not_listed"
    source: str  # cfg file (relative) or "Module.TheoremName"
    detail: str = ""  # plain English, e.g. "true in all 124,609 reachable states" / "All 29 obligations proved"
    states: int | None = None
    scope: list[Prose] = field(default_factory=list)  # sizes used for model checks ("1 client (c1), 1 key (k1)")
    via: str | None = None  # how the proof covers it, e.g. "IndInv includes TypeOK" / "theorem Safety states it"
    # Compact one-line sizes of the setup (only constants that are sets or numbers), e.g.
    # "Groups g1, g2 · Shards s1 · Keys k1 · MaxSeq 4"; the full list stays in ``scope``.
    sizes: str = ""


@dataclass
class Weakness:
    kind: str  # "vacuous" | "rarely_applies" | "unprotected_guard" | "not_inductive" | "unchecked_reads"
    text: str  # plain English with inline markup
    finding_id: str | None = None


@dataclass
class Guarantee:
    name: str
    kind: str  # "invariant" | "type" | "property" (eventually/temporal) | "refinement"
    statement: Prose | None  # plain English of the rule
    strength: str  # STRENGTH_*
    headline: str  # one line, e.g. "Proved for every size" / "Checked in all 124,609 states of 1 of 3 models"
    evidence: list[Evidence] = field(default_factory=list)
    weaknesses: list[Weakness] = field(default_factory=list)
    reads: list[str] = field(default_factory=list)  # state variables it looks at
    doc: str | None = None  # author's comment (unverified)


@dataclass
class NonGuarantee:
    """Something a reviewer might assume is guaranteed but is not."""

    kind: str  # "unchecked_state" | "unprotected_guard" | "unnoticed_step" | "no_liveness" | "unchecked_rule" | "scope"
    text: str
    subjects: list[str] = field(default_factory=list)
    finding_id: str | None = None


@dataclass
class GuaranteeReport:
    guarantees: list[Guarantee] = field(default_factory=list)  # ordered: broken, proved, checked, partial, unchecked; then name
    not_guaranteed: list[NonGuarantee] = field(default_factory=list)
    models: list[str] = field(default_factory=list)  # cfg files considered (matrix columns)
    matrix: dict[str, dict[str, str]] = field(default_factory=dict)  # rule -> cfg -> STRENGTH_* or "not_listed"
