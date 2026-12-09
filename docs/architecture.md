# tlaviz architecture

tlaviz is a **deterministic** (no AI, no heuristics that guess) transcompiler from
TLA+ specifications to Markdown + Mermaid, plus a local interactive web app to
explore, edit and model-check specs.

Guiding principle: **correctness above all**. We never hand-parse TLA+
semantics. The official SANY front-end (from `tla2tools.jar`) parses and
semantically resolves the spec and exports XML; we build the IR from that.
Source text shown to the user is always a verbatim slice of the file. When the
analyzer cannot be sure of something it says so (`uncertain` flags / "may"
wording) instead of guessing.

```
.tla/.cfg ─▶ SANY XMLExporter ─▶ tlaviz.sany (XML → raw tree)
                                     │
                                     ▼
                              tlaviz.analyze (IR: ModuleIR/SpecIR, roles,
                              var read/write sets, Next tree, state machines)
                                     │
               ┌─────────────────────┼──────────────────────┐
               ▼                     ▼                      ▼
     tlaviz.render_md       tlaviz.mermaid          tlaviz.server (JSON API +
     (Markdown docs)        (diagram builders)       static web UI)
                                                           │
                                     tlaviz.tlc ◀──────────┘
                     (run TLC -tool, parse traces/values, state graphs,
                      interactive successor exploration, PlusCal translate)
```

## Environment

* `tla2tools.jar` location: `$TLAVIZ_TLA2TOOLS`, else `~/.local/share/tlaplus/tla2tools.jar`,
  else `tla2tools.jar` found next to a `tlc` script on `PATH`. Resolved by
  `tlaviz.tools.find_tla2tools()`.
* Java: `$JAVA_HOME/bin/java` or `java` on PATH.
* TLC version on this machine is **2.19** (no `-dumpTrace`; use `-tool` output
  parsing). `-dump dot,actionlabels <file>` works.
* Python ≥ 3.10, **stdlib only** at runtime (no pip deps). Dev: `pytest`.
  Use the venv: `.venv/bin/pytest`.
* Frontend assets are vendored into `tlaviz/static/vendor/` (works offline).

## Module ownership

| Module | Responsibility |
|---|---|
| `tlaviz/ir.py` | IR dataclasses (the contract). Do not change field names without updating all users. |
| `tlaviz/results.py` | TLC result dataclasses + tagged TLA value JSON format. |
| `tlaviz/tools.py` | Locate java / tla2tools.jar, run subprocesses with timeouts. |
| `tlaviz/sany.py` | Run `tla2sany.xml.XMLExporter`, capture SANY errors as `Diagnostic`s, parse XML into a resolved node table. |
| `tlaviz/cfg.py` | Parse TLC `.cfg` files into `ModelConfig`. |
| `tlaviz/analyze.py` | Public entry point `analyze(path: str, cfg_path: str \| None = None) -> SpecIR`. |
| `tlaviz/mermaid.py` | Pure functions `SpecIR/StateGraph/trace -> str` Mermaid source. Must escape labels correctly. |
| `tlaviz/render_md.py` | `render_markdown(spec: SpecIR, *, tlc: TLCResult \| None = None, graph: StateGraph \| None = None) -> str` (single file) and `render_site(spec, out_dir)` (multi-file). |
| `tlaviz/tlc.py` | `run_tlc(...) -> TLCResult`, `parse_tool_output(text) -> TLCResult`, `parse_value(text) -> TLAValue`, `format_value(v) -> str`, `state_graph(...) -> StateGraph`, `initial_states(...)`, `successors(...)`, `translate_pluscal(path)`. |
| `tlaviz/server.py` | Local HTTP server (stdlib `http.server`, threaded) + JSON API. |
| `tlaviz/static/` | Single-page web UI (vanilla JS, no build step). |
| `tlaviz/cli.py` | `tlaviz render|serve|check|graph|json` CLI. |

## Python API signatures (cross-module contract)

```python
# tlaviz/analyze.py
def analyze(path: str, cfg_path: str | None = None) -> SpecIR: ...
def default_cfg(spec_path: str) -> str | None: ...   # <Name>.cfg next to the spec, if present

# tlaviz/cfg.py
def parse_cfg(text: str, path: str | None = None) -> ModelConfig: ...

# tlaviz/tlc.py
def run_tlc(spec_path: str, cfg_path: str | None = None, *, workers: int = 1,
            check_deadlock: bool | None = None, timeout: float | None = None,
            extra_args: list[str] | None = None,
            on_output: Callable[[str], None] | None = None,      # called with each raw output chunk/line
            cancel_event: threading.Event | None = None,
            coverage: bool = True) -> TLCResult: ...                # coverage: report action coverage at the end
def parse_tool_output(text: str, exit_code: int | None = None) -> TLCResult: ...   # exit code cross-checked
def parse_value(text: str) -> TLAValue: ...
def format_value(value: TLAValue) -> str: ...
def state_graph(spec_path: str, cfg_path: str | None = None, *, max_states: int = 2000,
                timeout: float | None = 120, precise_labels: bool = True) -> StateGraph: ...
def initial_states(spec_path: str, cfg_path: str | None = None, *, timeout: float | None = 60) -> list[GraphNode]: ...
def successors(spec_path: str, cfg_path: str | None, values: dict[str, TLAValue], *,
               timeout: float | None = 60, precise_labels: bool = True
               ) -> list[tuple[str | None, GraphNode]]: ...   # (action, state)
def translate_pluscal(spec_path: str) -> tuple[bool, str, list[Diagnostic]]: ...
# state_graph / initial_states / successors raise tlc.TLCError (with .result: TLCResult | None) on failure.
# GraphNode.id == tlc.state_id(values): a hash of the canonical values, identical across all three functions.
# successors() returns tlc.Successor items: 2-tuples (action, GraphNode) - unpack as before - with
# .args = {name: TLAValue} = the step's bindings (action parameters named as in the action's
# definition, e.g. Issue(client, operation), plus enclosing \E-bound names not passed on; {} when none;
# None when unavailable). Computed with an extra wrapper variable TLAVIZ_args (stripped from states):
# two choices reaching the same state are separate entries; the set of successor STATES is unchanged
# (asserted by the flattening equivalence test). witness/tour traces and relabel_trace set
# TraceState.args = [binding, ...] (every binding that yields exactly that step; never guessed).
# state_graph() does not compute bindings (GraphEdge.args stays None): they would multiply the states.
# Exploration ignores INVARIANT/PROPERTY/SYMMETRY/VIEW and deadlock; keeps CONSTANTS/CONSTRAINT/ACTION_CONSTRAINT.
# precise_labels: the next-state relation is rewritten (tlaviz/tlc_flatten.py, sound identities only:
# distributing /\ and \E over \/, expanding zero-parameter operators) into one wrapper operator per
# disjunct so edges carry the real action name (e.g. ReceiveConfig, not Next). Falls back silently to
# TLC's own labels when that is not possible. Run traces (run_tlc) always come from the original spec.
# TLCResult.status values: ok | invariant_violated | property_violated | deadlock | assumption_failed |
# error | parse_error | cancelled | timeout.

# tlaviz/render_md.py
def render_markdown(spec: SpecIR, *, tlc: TLCResult | None = None, graph: StateGraph | None = None,
                    unicode: bool = False) -> str: ...
def render_trace_markdown(result: TLCResult) -> str: ...   # standalone TLC result section
def render_site(spec: SpecIR, out_dir: str, **kwargs) -> list[str]: ...   # returns written files (relative)

# tlaviz/mermaid.py  (all return Mermaid source without the ```mermaid fence)
def module_graph(spec: SpecIR) -> str | None
def action_variable_graph(spec: SpecIR) -> str | None
def next_tree(spec: SpecIR) -> str | None
def call_graph(spec: SpecIR) -> str | None
def state_machine(sm: StateMachine) -> str
def state_graph(graph: StateGraph, *, max_nodes: int = 60) -> str | None
def trace_sequence(result: TLCResult) -> str | None

# tlaviz/server.py
def serve(root: str, *, host: str = "127.0.0.1", port: int = 8765, open_browser: bool = True) -> None
def make_server(root: str, host: str, port: int) -> ThreadingHTTPServer   # for tests (port 0 allowed)
```

## Determinism rules

* Same input ⇒ byte-identical Markdown. No timestamps, no absolute paths, no
  dict/set iteration order leaks (sort), no randomness.
* Mermaid node IDs are derived deterministically from names (sanitized + a
  stable suffix on collision), never from hashes of memory addresses.

## HTTP API (server ⇄ UI)

All JSON. Paths are relative to the workspace root given to `tlaviz serve`;
the server must reject paths escaping the root.

| Method & path | Body / query | Response |
|---|---|---|
| `GET /api/health` | `?refresh=1` re-probes | `{"ok", "tlaviz", "root", "java": {"ok","path","version"}, "tla2tools": {"ok","path","version"}, "modules": {name: bool}}` |
| `GET /api/files` | | `{"root": str, "root_path": str, "files": [{"path", "kind": "tla"\|"cfg"\|"md", "size", "mtime"}]}` (skips dot-dirs, `states/`, symlinks leaving the root) |
| `GET /api/file?path=` | | `{"path", "content", "mtime"}` (only `.tla`/`.cfg`/`.md`) |
| `PUT /api/file` | `{"path", "content", "expected_mtime"?}` | `{"ok": true, "path", "mtime"}` (create or overwrite; only `.tla`/`.cfg`/`.md`; 409 if `expected_mtime` no longer matches the file) |
| `POST /api/analyze` | `{"path", "cfg"?}` | `{"ir": <SpecIR json>, "markdown": str \| null, "markdown_error", "diagnostics": [...], "path", "cfg", "analyzed_at", "elapsed_ms", "cached"}` |
| `POST /api/check` | `{"path", "cfg"?, "workers"?, "deadlock"?: bool, "timeout"?: s}` | `{"job": id}` |
| `GET /api/jobs` | | `{"jobs": [{"id","kind","state","params","created"}]}` (lets the UI re-attach after a reload) |
| `GET /api/jobs/<id>` | `?since=<n>` returns only output after character offset n | `{"id","kind","state": "running"\|"done"\|"error"\|"cancelled","params","output": str (so far / since n),"output_length","result": TLCResult json \| null, "markdown": str \| null, "mermaid": trace sequence \| null, "error", "elapsed"}` |
| `POST /api/jobs/<id>/cancel` | `{}` | `{"ok": true}` |
| `POST /api/graph` | `{"path","cfg"?,"max_states"?}` | `StateGraph` json (+ `"mermaid"`: str \| null, `"max_states"`, `"cached"`) |
| `POST /api/graph/rules` | `{"path","cfg"?,"max_states"?}` | `tlaviz.graph_rules.rule_truth`: `{"available", "reason", "states", "evaluated": [node id], "rules": [{"name", "holds": [node id], "antecedents": [{"tla", "true": [node id]}]}], "cached"}` — per-state truth of each cfg INVARIANT (and of each implication antecedent) from one TLC exploration with self-loop probes `IF P THEN UNCHANGED vars ELSE FALSE`; `available` is False (with a plain-English `reason`) unless that exploration finished within `max_states` (State graph tab rule overlay) |
| `POST /api/explore/init` | `{"path","cfg"?}` | `{"states": [{"id", "values", "label"}]}` |
| `POST /api/explore/next` | `{"path","cfg"?,"state": {"values"}}` | `{"successors": [{"action","values","label","id"}]}` (cached per state) |
| `POST /api/pcal` | `{"path"}` | `{"ok", "output", "diagnostics", "content"}` (runs PlusCal translator in place; `content` is the new file text) |
| `GET /api/export?path=&cfg=` | | Markdown file download |

Errors are JSON `{"error": message, "status": code}`: 400 bad input, 403 path outside the root /
forbidden file type / failed origin check, 404 missing, 409 edit conflict, 415 non-JSON mutation,
501 a tlaviz module is not available, 503 Java / `tla2tools.jar` missing, 500 anything else.

Security: the server binds `127.0.0.1` by default. Every request must carry a `Host` header naming
the bound host (DNS-rebinding protection; skipped only when bound to `0.0.0.0`/`::`). Mutating
requests (`POST`/`PUT`) must be `Content-Type: application/json` and, when the browser sends them,
`Origin` must equal `http://<Host>` and `Sec-Fetch-Site` must be `same-origin`/`none` (CSRF). CORS
preflights are refused. Paths are resolved (following symlinks) and must stay inside the root.
Analysis, graph and explore results are cached keyed by spec, cfg and the mtimes of all
`.tla`/`.cfg` files in the spec's directory.

Default `cfg`: if omitted, use `<Spec>.cfg` next to the `.tla` file when it exists.

## Review mode (primary use case)

Target user: a software engineer with **no TLA+ knowledge** reviewing an
(often AI-generated) spec. They must quickly and *accurately* answer:
(1) does the model represent the design I had in mind? (2) which invariants are
claimed, are they actually checked, are they meaningful? Contract types live in
`tlaviz/review_types.py`. Every claim shown to the user must be either a
deterministic fact derived from SANY/TLC or explicitly marked as unknown.

```python
# tlaviz/english.py   (owner: analyzer agent) - pure, no TLC
def explain_definition(spec: SpecIR, name: str) -> Prose               # body in English
def explain_expression_at(spec: SpecIR, module: str, loc: Loc) -> Prose | None
def action_summaries(spec: SpecIR) -> dict[str, ActionSummary]         # every ROLE_ACTION def
def variable_summaries(spec: SpecIR) -> dict[str, VariableSummary]
def model_scope(spec: SpecIR) -> list[Prose]                           # constants/model values in plain words
def invariant_conjuncts(spec: SpecIR, name: str) -> list[tuple[str, Prose]]  # verbatim top-level conjuncts (through \A) + English
def implication_antecedents(spec: SpecIR, name: str) -> list[str]      # verbatim A for each  [\A x \in S :] A => B  inside the invariant
def rule_headline(spec: SpecIR, name: str) -> str   # one formula-derived sentence (<= FLAT_LIMIT=140 shown chars) else the name in words ("At most once"); never the doc comment
def doc_title(defn: Definition) -> str | None       # first sentence of the author's comment (unverified); a leading "AMO:" label is dropped
```

Prose roles (`Prose.role`, set by english.py on every structural node; `None` = plain sentence):

- `"if"`: text `"If"`, children `[condition, then]` (+ `else` for IF/THEN/ELSE). The condition is a plain
  sentence or a structural node (e.g. `"all"`); the `"then"` node (text `"then"`) holds the consequence as
  its children; `"else"` (text `"otherwise"`) likewise. Never render a dangling "then:" bullet - draw an IF/THEN block.
- `"all"` / `"any"`: every child must hold / at least one child holds (text "All of the following hold:" /
  "At least one of the following holds:").
- `"forall"` / `"exists"`: text is the lead ("For every `x` in S:", "There is some `x` in S such that:",
  "There are no two different `a`, `b` in S such that:"), children = the body.
- `"case"`: children are `"if"` nodes (one per arm) and an optional final `"else"` (OTHER).
- `"not"`: "It is not true that:" + one child. `"let"`: "where:" + one child per LET definition; may appear
  as the last child of any node.
Short structures without nested quantifiers/IF/CASE are written as one sentence instead (role `None`):
"If A and B, then C", "A, B, and C all hold", "At least one of A or B holds",
"For every x in S where P: Q", "No two different entries of f have the same a and b".

```python

# tlaviz/review_static.py   (owner: analyzer agent) - pure, no TLC
def static_findings(spec: SpecIR) -> list[Finding]

# tlaviz/review.py   (owner: tlc agent) - runs TLC
def run_review(spec_path: str, cfg_path: str | None = None, *, timeout: float | None = 600,
               on_progress: Callable[[str], None] | None = None,
               cancel_event: threading.Event | None = None) -> ReviewReport
def witness(spec_path: str, cfg_path: str | None, action: str, *, timeout: float | None = 300) -> TLCResult
    # shortest behavior whose LAST step is `action`; status "ok" + trace when found, "not_found" if unreachable
def explain_violation(spec_path: str, cfg_path: str | None, invariant: str,
                      values: dict[str, TLAValue], *, timeout: float | None = 60) -> list[ConjunctStatus]

# Semantics of tlaviz/review.py (see its module docstring):
# * main run = the user's model exactly as configured (+ coverage) - the verdict.
# * exploration run = wrapper with the flattened next-state relation (one operator per
#   action, see tlc_flatten) + one probe `(A) /\ UNCHANGED vars` (self-loop: reachable
#   states unchanged) per invariant antecedent; no invariants/properties/deadlock/
#   SYMMETRY/VIEW. action_coverage[a] = number of steps TLC generated with action a
#   (0 = never enabled); 0 and "vacuous" are only reported when this run finished.
# * witness: history variable TLAVIZ_hit set by the target action's step (preferring
#   steps that change some variable), INVARIANT ~TLAVIZ_hit, BFS => shortest trace.
# * explain_violation: Init fixes the state, one PrintT invariant per conjunct.

# tlaviz/render_review.py   (owner: renderer agent)
def render_review_markdown(spec: SpecIR, report: ReviewReport | None = None) -> str
def narrate_trace(spec: SpecIR, result: TLCResult) -> list[Prose]       # step-by-step story
def prose_to_markdown(p: Prose, *, depth: int = 0) -> str                # resolves {{def:..}} markup into links
```

HTTP additions (owner: webui agent):

| Method & path | Body | Response |
|---|---|---|
| `POST /api/review/static` | `{"path","cfg"?}` | `{"actions": {name: ActionSummary}, "variables": {...}, "findings": [...], "scope": [...], "invariants": {name: Prose}, "definitions": {name: Prose}, "markdown": str}` (fast, no TLC) |
| `POST /api/review/run` | `{"path","cfg"?}` | `{"job": id}` → job result is `ReviewReport` json + `"markdown"` |
| `POST /api/witness` | `{"path","cfg"?,"action"}` | `{"job": id}` → job result `TLCResult` + `"story": [Prose]` |
| `POST /api/explain` | `{"path","cfg"?,"invariant","values"}` | `[ConjunctStatus]` (cached) |
| `GET /api/models` | | `{"models": [{"spec", "cfg", "label", "description", "match"}], "specs_without_model": [path]}` — groups each `.cfg` with its spec: same name, else the spec (incl. its `EXTENDS` in the same folder) that declares every constant the cfg assigns and defines every name it references (text scan, used for the sidebar only). `label` is the cfg name minus the shared prefix; `description` is the cfg's first `\*` comment line. |

| `GET /api/changes?path=&since=` | | `{"token", "changed"}` — fingerprint of the spec folder's .tla/.cfg files; the page polls it every 3 s and reloads quietly (or shows a Refresh banner while you type / a run is going). |
| `GET /api/marks?path=&cfg=` | | `{"path", "marks": {"kind:name": {kind, name, state: reviewed\|stale\|gone, note, reviewed_at, changed?: [{name, before, after}]}}}` — `marks.mark_status`; stored in `$TLAVIZ_DATA_DIR` (default `~/.local/share/tlaviz/reviews`), never in the user's folder. Setup names are root-relative cfg paths. |
| `PUT /api/marks` | `{"path","cfg"?,"kind": rule\|step\|variable\|setup\|proof,"name","reviewed": bool,"note"?}` | same as GET (404 unknown item, 400 bad kind) |
| `GET /api/comments?path=&cfg=` | | `{"path", "threads": [thread + anchor_state same\|changed\|gone + changed + current_sources], "counts": {open, answered, resolved}}` — `comments.threads_with_state` (anchor sources/fingerprint stripped) |
| `POST /api/comments` | `{"path","cfg"?,"anchor": {"kind": rule\|step\|variable\|setup\|proof,"name"} \| {"kind":"lines","file": root-rel path in the spec's folder,"start","end"} \| {"kind":"spec"},"text","setup"?}` | `{"thread"}` — writes `<spec dir>/.tlaviz/comments.json` (the only write into the user's folder; explicit user action) |
| `POST /api/comments/<id>/reply` | `{"path","text"}` | `{"thread"}` (author "reviewer" → status open) |
| `POST /api/comments/<id>/status` | `{"path","status": open\|resolved}` | `{"thread"}` |
| `GET /api/comments/agent-instructions` | | `{"text"}` (= `tlaviz comments agent-instructions`) |
| `POST /api/proof` | `{"path","cfg"?,"proof"?: rel path of one proof module,"fresh"?: bool}` | `{"job": id}` → job (`"kind": "proof"`, plain-English `"progress"`) result `{"proofs": [ProofReport + "rel_path"]}` from `tlaps.run_tlapm` on the static outline of `proofs.proofs_for` (`fresh` disables tlapm fingerprints) |

`GET /api/models` also returns `"proofs": [{"spec","proof","label": "Proof: <Module>"}]` (via
`proofs.find_proof_modules`); proof modules are no longer listed in `"specs_without_model"`.
`/api/review/static` also returns `"proofs": [ProofReport + "rel_path"]` (static outline, no tlapm),
`"proof_conjuncts": {inductive_invariant: [{"tla","prose"}]}`, merges `proofs.proof_findings` into
`"findings"` and English for the proof modules' definitions into `"definitions"`.

Notes on the review endpoints as implemented: `/api/review/static` also returns `"invariant_names"`,
`"property_names"` (cfg order), `"conjuncts": {inv: [{"tla","prose"}]}`, `"antecedents": {inv: [tla]}`,
`"ok"` and `"errors": {part: message}` (each part is computed independently so one failing module
does not blank the page); it is cached like `/api/analyze`. Review / witness jobs are ordinary jobs
(`GET /api/jobs/<id>`) with `"kind": "review"|"witness"`, `"progress": [plain-English messages]`,
and `"story": [Prose] | null` (narrate_trace of the counterexample / witness). Witness results are
cached per (spec, cfg, action, file mtimes).

## Design visualization

Goal: a non-TLA engineer sees the design as a whiteboard picture and as real
example runs. Types in `tlaviz/review_types.py` (Actor, StatePiece, Channel,
ActionRole, DesignModel, TraceEvent, Change, Lifecycle).

```python
# tlaviz/design.py (owner: analyzer agent) - static, deterministic
def design_model(spec: SpecIR) -> DesignModel
def trace_events(spec: SpecIR, design: DesignModel, trace: list[TraceState]) -> list[TraceEvent]   # pure value diffs

# tlaviz/explore_viz.py (owner: TLC agent)
def lifecycle(spec_path, cfg_path, expression: str, *, max_states=200_000, timeout=120) -> Lifecycle
    # expression must be a pure path: var, var[key], var.field (keys: literals/model values); PathError otherwise.
    # Exact projection of tlc.state_graph (cached per spec/cfg/contents/max_states); complete=False if truncated.
    # Where the path does not exist in a state the node is "(<prefix> = <scalar>)" e.g. "(current[c1] = none)".
def lifecycle_candidates(spec_path, cfg_path) -> list[str]   # expressions with small value sets, e.g. "phase", "current[c1].hasResult"
    # suggestions from the first 10,000 states (BFS) - fast on big models
def tour(spec_path, cfg_path, *, timeout=120) -> TLCResult   # shortest behavior in which every action occurs (status not_found/timeout otherwise)
    # actions that never happen are left out (named in summary); prefers steps that change something
def relabel_trace(spec_path, cfg_path, trace, *, max_steps=50) -> bool   # precise action names for traces of the original spec
    # (run_review applies it to the main counterexample)

# tlaviz/mermaid.py / render_review.py (owner: renderer agent)
def design_diagram(design: DesignModel, *, highlight: dict | None = None) -> str   # flowchart with actor subgraphs, channels, steps
def sequence_diagram(design: DesignModel, events: list[TraceEvent]) -> str          # sequenceDiagram of a real run
def lifecycle_diagram(lc: Lifecycle) -> str                                          # stateDiagram-v2
```

HTTP (owner: webui agent): `POST /api/design` → `{"design", "mermaid"}`; `POST /api/lifecycle {"path","cfg","expression"}` (job);
`POST /api/tour` (job → TLCResult + events + mermaid); trace/witness results also carry `"events"` and `"sequence"`.

As implemented (webui): `POST /api/design {"path","cfg"?}` → `{"design": DesignModel, "mermaid": str|null}` (cached per analysis);
`POST /api/tour` and `POST /api/lifecycle {"path","cfg"?,"expression","max_states"?}` are jobs (results cached per file mtimes;
lifecycle jobs carry `"mermaid"` = lifecycle_diagram); `POST /api/lifecycle/candidates {"path","cfg"?}` → `{"candidates": [str]}` (sync, cached);
`POST /api/events {"path","cfg"?,"trace": [TraceState json]}` → `{"events": [TraceEvent], "sequence": str|null}` for any trace
(used for mutation / vacuity traces). Review, witness and tour jobs include `"events"` and `"sequence"` for their trace.
tour/lifecycle/lifecycle_candidates are looked up in `tlaviz.explore_viz` (falling back to `tlaviz.review`); diagram builders
in `tlaviz.mermaid` (falling back to `tlaviz.render_review`).

## Refinement

A model may claim to behave like a simpler (abstract) spec via
`Inst == INSTANCE Abstract WITH v <- expr, ...` plus a checked property
`Inst!Spec` (cfg PROPERTY) or theorem `Spec => Inst!Spec`. Review mode leads
with the abstract spec (what you actually need to agree with), then shows the
mapping, the step correspondence, and evidence the claim is checked and
non-vacuous. Types: `MappingEntry`, `StepCorrespondence`, `Refinement`,
`AbstractTraceState` in `review_types.py`.

```python
# tlaviz/refinement.py (owner: analyzer agent) - static
def refinements(spec: SpecIR, *, spec_dir: str | None = None) -> list[Refinement]
def induced_cfg(abstract_path: str, impl_spec: SpecIR) -> str | None   # cfg text for reviewing the abstract spec alone

# tlaviz/review.py (owner: TLC agent) - dynamic
def refinement_correspondence(spec_path, cfg_path, ref: Refinement, *, timeout=300,
                              main=None, cancel_event=None, workers=None) -> Refinement
def abstract_trace(spec_path, cfg_path, ref: Refinement, trace: list[TraceState], *, timeout=120) -> list[AbstractTraceState]
```

Semantics (TLC agent): `refinement_correspondence` runs the flattened impl relation with coverage probes
`I_i /\ (IF ~UNCHANGED AbsVars /\ Inst!A_j THEN TRUE ELSE FALSE)` (one per impl leaf × abstract leaf of the
abstract Next, quantified with its verbatim bounds through a helper instance) plus an "invisible" probe
`I_i /\ (IF UNCHANGED AbsVars ...)` and per-abstract-variable change probes. Probes only filter successors of
`I_i`, so the explored state space equals the real one; counts are TLC "found" transitions. A visible step is
required for an abstract match (abstract actions that may stutter, e.g. a read, would otherwise match every
invisible step). Counts/never-matched/never-changing are reported only when the run is exhaustive; otherwise
they are `None` with a note. `status` comes from the main run: "holds" only if the claim property was in the
cfg, the run finished and no violation; "violated" with trace; "unchecked" otherwise. If the static analyzer
found no claim definition, a PROPERTY mentioning `Inst!Spec` or both `Inst!Init` and `Inst!Next` is used (with a
note). TLC runs with `-coverage` get a larger Java heap (half the available RAM, 1–8 GB; override with
`TLAVIZ_TLC_HEAP`, e.g. `6g`) because TLC's coverage profiler can need GBs; running out of memory becomes a
plain-English note, never a crash. `abstract_trace` replays the trace exactly in one TLC run and prints the mapped values per state and the
abstract action(s) satisfied per step (None = invisible step). Findings (`<key>` = instance name):
`refinement-violated:<key>` (error), `refinement-holds:<key>` (info), `refinement-unchecked:<key>` (info),
`refinement-never-does:<key>:<action>` (warning), `refinement-frozen:<key>:<var>` (error, vacuous).

As implemented (webui): `POST /api/review/static` returns `"refinements": [Refinement + "abstract_doc", "abstract_rel",
"abstract_actions", "abstract_variables", "mapping_mermaid"]` and `"induced": bool`. `POST /api/induced {"path","cfg","abstract"?}`
→ `{"path","cfg","abstract_module","abstract_path","impl","label"}` writes the induced model (refinement.write_induced_model plus
copies of the abstract module's sibling `.tla` files) to `$TLAVIZ_CACHE/induced/<root-hash>/<key>/` (default `~/.cache/tlaviz`),
never into the user's folder; it is addressed by the read-only virtual paths `@induced/<key>/<file>` that every endpoint accepts
(writes are refused). Endpoints taking `{"path","cfg"}` also accept `{"path": <abstract>, "induced_from": {"path","cfg"}}`.
`POST /api/abstract_trace {"path","cfg","trace","abstract"?}` → `{"abstract_module", "states": [AbstractTraceState]}`
(two-level replay). `/api/lifecycle/candidates` is bounded (20k states / 30 s) and answers `{"candidates": [], "too_big": true,
"message"}` instead of failing on big models.

## Guarantees

The centerpiece of review mode: what is established about the system and how
strongly (proved for every size > checked exhaustively for a configuration >
partially checked > unchecked; broken shown first). Types: `Evidence`,
`Weakness`, `Guarantee`, `NonGuarantee`, `GuaranteeReport` in `review_types.py`.

```python
# tlaviz/guarantees.py (owner: analyzer agent) - pure aggregation, no TLC
def guarantees(spec: SpecIR, reports: dict[str, ReviewReport | TLCResult | None], *,
               proofs: list[ProofReport] | None = None) -> GuaranteeReport
    # reports: cfg path (relative) -> latest full review (preferred) or plain TLC result for that cfg, None = not run
```
HTTP (webui): `POST /api/guarantees {"path"}` → GuaranteeReport from cached results of all cfgs of the spec;
`/api/analyze` and `/api/review/static` never wait for a re-analysis after an edit: they answer with the previous result (`"stale": true`, plus the folder `"token"`) while the fresh one is computed in the background (`/api/analyze` with `"fresh": true` waits — used after saving in the editor). `/api/review/static` also lists `model_invariant_names` / `model_property_names` (rules of every setup, for the model review page); marks/comments reads report `analysis_stale`.
`POST /api/check-all {"path", "cfgs"?, "timeout"?}` (job) runs every cfg of the spec (or only the listed
`cfgs`) and refreshes the cache. As implemented, each guarantee also carries `rule_headline`
(english.rule_headline) and `/api/review/static` returns `headlines: {rule: sentence}`; rule cards use the
author's comment as title (tagged unverified) with the verified headline / role-based Prose under
"What the formula actually checks". `POST /api/setups {"path"}` → `{"setups": [Setup + cfg, label,
last_result]}` (setups.compare_setups over the cfgs assigned to that spec by /api/models).
