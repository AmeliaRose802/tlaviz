# tlaviz

## Reviewing an AI-generated TLA+ spec without knowing TLA+

You described a design to an AI. It wrote a TLA+ model and told you *"all invariants hold"*.
TLA+ looks intimidating, so you would have to take its word for it — and AIs are often wrong:
the rule that matters is missing, never actually checked, or true for a silly reason.

**tlaviz review** turns the model into a *reviewer's guide* you can read in a few minutes, in
plain English, without learning TLA+:

```sh
tlaviz review MySystem.tla -o MySystem.review.md     # runs the TLC model checker
tlaviz review MySystem.tla --static                  # instant, nothing is verified
```

The guide opens with **What is guaranteed about this system**: every rule in plain English,
grouped by how strongly it is established — 🟢 *proved for every size* (TLAPS) · 🔵 *checked in
every state of this setup* (TLC, exhaustive) · 🟡 *partially checked — nothing guaranteed* ·
🔴 *broken* · ⚪ *not checked* — with the evidence (which proof, which models, how many states,
which sizes), weak spots, a list of what is **not** guaranteed, and a rules × models table when
there are several configurations. Then, top to bottom:

0. **Can you trust this result?** — a seven-question checklist for spotting a bluff, each answered
   from evidence (✅ / ⚠️ / ❌ / ❔): *what exactly was claimed and by which tool* (a TLC pass only
   covers this configuration's sizes; a TLAPS proof covers all sizes); *did the check actually
   finish* (no error, nothing left unexplored — a timeout is "unchecked", not "verified"); *could it
   pass for a silly reason* (actions never taken, rules whose "if" part never applies, planted bugs
   that go unnoticed); *does each rule say what its name claims*; *does the proof have escape
   hatches* (`OMITTED` steps, axioms, a theorem about a weaker spec); *design vs. code*; and *are
   the fairness assumptions behind "eventually" promises realistic*.
1. **Verdict** — a traffic light: how many problems need your attention, each linked to its
   explanation, and whether the model was actually checked (and how many states were explored).
2. **What this model describes** — the things in the system and their sizes ("2 groups (g1, g2)"),
   every piece of data it tracks (what kind of value, how it starts, which actions change it,
   which rules check it), a diagram of which actions touch which data, and stage diagrams for
   step-by-step processes. *Does this match the design you had in mind?*
3. **What must always be true** — one card per rule (invariant), in plain English, with a status
   chip: ✅ held in all N states · ❌ broken · ⚠️ never checked (not in the model config) ·
   ⚠️ possibly meaningless (its "if" part never happens, so it is never really tested). Each card
   lists which actions could break it and explains the helper terms it uses.
4. **What can happen** — every action as *When … Then …*, how often it occurred during checking,
   and a warning for actions that **never** happen (dead code that was never checked).
5. **What must eventually happen** — progress promises, or a clear warning that there are none
   (a system that does nothing at all would pass).
6. **What went wrong** — if a rule breaks, the counterexample as a numbered story showing only
   what changed at each step, and which parts of the rule are false at the end.
7. **What this check does not cover** — sizes, unchecked rules, data no rule looks at.

When the model has been checked, the guide also shows **"Would the checks notice a bug?"** —
small bugs planted in copies of the model (a removed condition, a disabled action) and whether any
rule catches them — and, next to each rule, how often its "if" part actually applies
("in 12 of 2,554 states").

**Refinement ("behaves like a simpler spec").** If the model claims to implement a simpler
spec (`Abs == INSTANCE Simple WITH x <- ..., ...` plus a checked `PROPERTY Abs!Spec` or a theorem
`Spec => Abs!Spec`), the guide leads with it: the simple spec is what you really need to agree
with, so it is explained first (its variables, its actions as *When … Then …*, a picture). Then
come a diagram of **how the detailed state maps onto the simple state** (each simple-spec
variable and the formula computing it), **which detailed steps perform which simple steps**
(the rest have no visible effect), whether the claim is checked and holds, and warnings when it
is vacuous (simple-spec steps that never happen, simple-spec variables that never change).
Counterexamples and example runs get a two-level view: what the simple spec sees, above the
detailed sequence diagram. The trust checklist gains question 8, *"Does it really behave like
the simpler spec?"*.

**Proofs (TLAPS).** If the spec comes with proofs, a *Proofs* section explains each theorem in
English with a status chip (✅ proved by TLAPS for **all** sizes · ❌ N steps failed · ⚠️ steps
skipped · ❔ not checked), maps the usual three parts (base case → inductive step → wrap-up),
asks "it proves X — is that the rule you care about?", lists everything the proof takes for
granted (assumptions, axioms, `OMITTED` steps), and shows the *strengthened rule* (inductive
invariant) with the extra facts the proof needed. If the model checker finds that the
strengthened rule is not inductive, the counterexample to induction (CTI) is shown as a
before → after pair and explained: usually an impossible state the rule fails to exclude — a gap in
the proof, **not** a bug in the system.

Everything is **deterministic** — no AI is involved. The English comes from fixed rules over the
parsed spec; when no rule applies, the original code is shown instead of a guess. Comments
found in the spec are labelled as *written by its author, not verified* — they may be wrong too.
TLA+ source is always one click away (**Show TLA+**).

### Walkthrough: the Die Hard puzzle

`examples/DieHard.tla` models two jugs (3 and 5 gallons) and claims the rule `NotSolved`
("the big jug never holds 4 gallons"). `tlaviz review examples/DieHard.tla` reports:

* **Verdict:** ❌ 1 problem — the rule `NotSolved` is broken.
* **What went wrong:** *1. Start: big is 0, small is 0. 2. FillBig happens: big becomes 5.
  3. BigToSmall happens: big becomes 2, small becomes 3. …* until big is 4 — which is exactly the
  puzzle's solution.
* **Data no rule checks:** `small` — a hint that an important rule may be missing.

See [`docs/examples/`](docs/examples/) for complete guides (`*.review.md`) next to the full
technical references (`*.md`).

## Also: technical documentation and exploration

**tlaviz** also turns TLA+ specifications into cross-linked, diagram-rich Markdown for TLA+
users, and gives you a local web app to explore, edit and model-check them.

It is a *deterministic transcompiler*, not an AI summarizer: the spec is parsed and
semantically resolved by the official SANY front-end (from `tla2tools.jar`), every code
excerpt is a verbatim slice of your file, and the same input always produces byte-identical
output. Inspired by [crystal-cryptal](https://github.com/AmeliaRose802/crystal-cryptal)
(Cryptol → Markdown).

```
.tla/.cfg ─▶ SANY ─▶ IR (actions, variable read/write sets, Next tree, state machines)
                       ├─▶ reviewer's guide     (tlaviz review)
                       ├─▶ Markdown + Mermaid   (tlaviz render)
                       ├─▶ TLC results / traces (tlaviz check)
                       └─▶ interactive explorer (tlaviz serve)
```

## Install

```sh
pip install -e .            # Python ≥ 3.10, no runtime dependencies
pip install -e '.[dev]'     # + pytest
```

tlaviz drives the real TLA+ tools, so you also need:

* **Java 11+** (`java` on `PATH` or `JAVA_HOME`).
* **`tla2tools.jar`** from the [TLA+ releases](https://github.com/tlaplus/tlaplus/releases).
  tlaviz looks for it in `$TLAVIZ_TLA2TOOLS`, then `~/.local/share/tlaplus/tla2tools.jar`,
  then next to a `tlc` script on `PATH`:

  ```sh
  export TLAVIZ_TLA2TOOLS=/path/to/tla2tools.jar
  ```

## Quick start

```sh
tlaviz review examples/DieHard.tla -o DieHard.review.md   # plain-English reviewer's guide (runs TLC)
tlaviz render examples/DieHard.tla > DieHard.md       # technical reference (uses DieHard.cfg if present)
tlaviz render examples/DieHard.tla -o docs/diehard/   # multi-page site: index.md, actions.md, definitions.md
tlaviz render examples/DieHard.tla --check -o DieHard.md   # ... including TLC results and the counterexample
tlaviz check  examples/DieHard.tla --markdown         # model-check; exit code 1 on a violation
tlaviz serve  examples/                               # interactive explorer at http://127.0.0.1:8765
```

Open the generated Markdown on GitHub, in VS Code's preview, or in `tlaviz serve` — Mermaid
diagrams render natively in all three. Rendered examples live in [`docs/examples/`](docs/examples/).

## CLI reference

| Command | What it does |
|---|---|
| `tlaviz review SPEC.tla [--cfg F] [--static] [--all-models] [-o OUT.md] [--timeout S] [--reference LINK] [-q]` | Plain-English reviewer's guide (see above). Runs TLC unless `--static`. Without `--cfg` it reviews the model across **all its setups** (every `.cfg` next to the spec that fits it): one guide, guarantees aggregated over the setups (rules × setups table), plus a short section per setup with only its sizes, `<-` replacements, behavior/fairness, stuck-state check, author's note, the rules it checks and its result. `--cfg F` reviews one setup; `--all-setups` (alias `--all-models`) adds the others again. Exit code 1 if any problem (error finding) is reported. `--reference` links the technical reference. |
| `tlaviz render SPEC.tla [--cfg F] [-o OUT] [--unicode] [--check] [--graph] [--max-states N] [--max-nodes N] [--workers N]` | Render documentation. `OUT` ending in `.md` → one file; any other path → a directory with `index.md`, `actions.md`, `definitions.md`. Default: stdout. `--unicode` shows code as `∧ ∨ ∈ ≜ ⟨ ⟩`; `--check` runs TLC and appends results; `--graph` appends the reachable state graph. |
| `tlaviz json SPEC.tla [--cfg F] [-o FILE]` | Print the analyzed intermediate representation (IR) as JSON. |
| `tlaviz check SPEC.tla [--cfg F] [--workers N] [--no-deadlock] [--timeout S] [--markdown] [-q]` | Run TLC, streaming its output to stderr; print a summary and the trace (or Markdown with a trace diagram). |
| `tlaviz graph SPEC.tla [--cfg F] [--max-states N] [--max-nodes N] [--format mermaid\|json\|dot] [-o FILE]` | Compute the reachable state graph with TLC. |
| `tlaviz serve [ROOT] [--host H] [--port 8765] [--no-browser]` | Start the local web explorer over the `.tla`/`.cfg` files under `ROOT`. |

If `--cfg` is omitted, `SPEC.cfg` next to the spec is used when it exists.

**Exit codes:** `0` success · `1` the spec has errors or TLC found a violation · `2` usage or
I/O error · `3` Java / `tla2tools.jar` not found.

## What the document contains

| Section | Contents |
|---|---|
| At a glance | Constants, variables, actions, invariants, properties, PlusCal, SANY status — all linked. |
| Diagnostics | SANY errors/warnings as GitHub alert callouts. |
| Model configuration | The `.cfg`: `INIT`/`NEXT`/`SPECIFICATION`, invariants, properties, constant assignments, overrides (`<-`), symmetry, deadlock checking. |
| State variables / Constants | Tables with doc comments, model values, and which actions may modify / read each variable. |
| Behavior | `Init`, `Next`, `Spec` with verbatim source. |
| Next-state relation | Diagram + outline of how `Next` decomposes into actions. |
| Actions × variables | A matrix (✏️ may modify · 👁 reads · `=` `UNCHANGED` · blank = not mentioned) and a "who writes what" diagram. |
| Control-state machines | `pc`-style variables drawn as state diagrams. |
| Actions | One card per action: doc comment, parameters, verbatim source, *May modify / Reads / Unchanged / Not mentioned*, what it uses and what uses it. Branches of `Next` that are themselves disjunctions of actions (e.g. PlusCal's `proc(self)`) are listed as *action groups*; action-level operators used only inside other actions as *action fragments*. |
| Invariants and properties | Type invariants, invariants, temporal properties, constraints. |
| Other definitions | Helpers grouped by level (constant / state / action / temporal). |
| Assumptions and theorems | Verbatim `ASSUME`/`THEOREM`s. |
| Definition call graph | Who refers to whom, colored by role. |
| Model checking (optional) | Status banner, statistics, counterexample diagram, a step-by-step table with changed values marked ✱, lasso/stuttering notes, coverage. |
| Reachable state graph (optional) | Small state spaces drawn in full. |

Values are shown the way developers expect (`[1, 2]` list, `{a, b}` set, `{ c1 → 0 }` map,
`{ client: c1 }` record, `Get { key: k1 }` for tagged records, `empty list` instead of `<<>>`), with a
**Type** column (`Map<Clients, number>`), so no TLA+ value syntax is needed to read a trace. The raw
TLC text stays available behind **Show TLA+**.

### The diagrams

* **Module structure** — `EXTENDS` (solid) and `INSTANCE` (dashed) edges; standard modules in grey.
* **Next-state relation** — the tree of "one of these happens" alternatives, "pick any … from …"
  choices and actions (highlighted) that make up `Next`. One step of the system follows one path from the root to an action.
* **Who writes what** — actions on the left, variables on the right; a solid arrow means the action
  *may* modify the variable, a thin grey line that it only reads it. Uncertain actions are dashed red.
* **Control-state machine** — for variables like PlusCal's `pc`: states are the literal values,
  arrows are labelled with the actions that move between them. Marked *incomplete* if some
  action's effect could not be resolved.
* **Definition call graph** — every user definition that refers to another, colored by role
  (Spec, Init, Next, action, invariant, property, helper …).
* **Counterexample** — the error trace as a chain of states: the first box lists every variable,
  later boxes only what changed (bold), arrows name the action; a dashed back-edge closes a
  lasso ("back to state N"), a dashed self-loop means stuttering. The final (bad) state is red.
* **Reachable state graph** — every state (initial states in green) and transition, when the
  state space is small enough to read.

### Telling tlaviz who owns what

The design picture infers participants from the spec: a constant set such as `Clients` becomes a
participant when state is a function over it (`nextSeq \in [Clients -> Nat]`) and steps pick a member
(`\E c \in Clients : Issue(c)`). A single implicit server, or server state indexed by client
(`amoCache[client]`), cannot be inferred. Say it in a comment on the declaration or definition:

```tla
VARIABLES
    \* The server's at-most-once cache, one entry per client.
    \* @tlaviz owner: Server
    amoCache

\* @tlaviz actor: Server
ServerHandle(m) == ...
```

* `@tlaviz owner: <Name>` on a variable (or above a `VARIABLES` line, for every name in it) and
  `@tlaviz actor: <Name>` on an action override the inference. `owner: none` means shared state;
  `actor: none` means the environment (for example message loss).
* A name that is not a constant set, such as `Server`, creates a participant with that name and no
  members.
* Annotations are what the author says, not facts tlaviz checked. They are shown as
  *author annotation (unverified)*.

Comments work the same way as documentation. A comment directly above a definition, `THEOREM`, `LEMMA`,
`ASSUME` or `AXIOM` (with no blank line between) describes that item. A comment above `CONSTANTS` or
`VARIABLES` describes every name in the list that has no comment of its own. A comment followed by a
blank line is a **section heading** for the definitions below it, not the description of the first one.

## How correctness is ensured

* **SANY does the parsing.** tlaviz never re-implements TLA+ parsing or name resolution; it uses
  SANY's semantic XML export, so `LET`, `INSTANCE`, operator parameters, `RECURSIVE` etc. are
  resolved exactly as TLC sees them. If SANY reports errors, they are shown first and the rest is
  flagged as possibly incomplete.
* **Verbatim source.** Code blocks are slices of the original file, never re-printed.
  `--unicode` only swaps operator *tokens* (it never touches strings, comments or identifiers, and
  keeps `/\` / `\/` bullet alignment).
* **Conservative analysis.** Variable effects are over-approximations worded as "may modify".
  Whenever the analyzer cannot be sure (e.g. a primed variable inside a higher-order operator
  argument) the definition is marked ⚠️ *uncertain* instead of guessing.
* **Deterministic output.** No timestamps, no absolute paths, sorted sets, stable anchors
  (`#def-Name`, `#var-name`, `#const-Name`) — safe to commit and diff.
* **Valid Markdown and Mermaid.** Table cells escape `|` (so `\/` and `|->` cannot break
  tables), code fences grow to avoid collisions with backticks in the source, and every Mermaid
  label is quoted and entity-escaped with keyword-safe node IDs. The test suite renders every
  diagram generated for the examples with real Mermaid in headless Chromium.

## Interactive explorer

`tlaviz serve [ROOT]` starts a local web app (stdlib HTTP server, offline assets) where you can
browse and edit the specs under `ROOT`, see the rendered documentation update live, run TLC with
streaming output, step through counterexamples, and explore the state space interactively by
choosing successor states yourself.

## Development

The current test suite is kept local and is not included in this repository because
it contains unpublished lab material. Shard/lab models and their generated
documentation are also excluded by `.gitignore`; the commands below require the
local test suite.

```sh
.venv/bin/pytest                        # unit, golden and CLI tests
UPDATE_GOLDEN=1 .venv/bin/pytest tests/test_render_md.py   # regenerate tests/golden/*.md
```

Mermaid validation (`tests/test_mermaid.py::test_all_diagrams_render_in_mermaid`) needs Node.js
and puppeteer; it is skipped otherwise:

```sh
npm i --prefix ~/.cache/tlaviz-mmdc @mermaid-js/mermaid-cli   # or set TLAVIZ_MMDC_DIR
```

See [`docs/architecture.md`](docs/architecture.md) for the module layout and the IR contract.
