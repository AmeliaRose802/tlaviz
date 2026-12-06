# Reviewer's guide: `MoveImpl`

Model `MoveImpl` — setup **default** (`MoveImpl.cfg`)

This guide explains, in plain English, what this model describes and which rules it promises. It is generated mechanically from the specification (no AI): every sentence comes from a fixed rule, and anything without a rule is shown as the original code. Click **Show TLA+** to see the exact source behind any card.

> A two-phase implementation of AtomicMove.

**Contents:** [What is guaranteed](#guarantees) · [Verdict](#verdict) · [Can you trust this result?](#trust) · [Behaves like a simpler spec](#refines) · [The design at a glance](#design) · [What this model describes](#describes) · [What must always be true](#always) · [What can happen](#happen) · [What must eventually happen](#eventually) · [Proofs](#proofs) · [What went wrong](#wrong) · [What this check does not cover](#limits) · [All findings](#findings) · [Terms used](#terms)

## <a id="guarantees"></a>What is guaranteed about this system

Every rule the model states, grouped by how strongly it is established: 🟢 Proved for every size · 🔵 Checked in every state of this setup · 🟡 Partially checked — nothing guaranteed · 🔴 Broken · ⚪ Not checked. Only 🟢 and 🔵 are real guarantees; 🟢 holds for systems of **any** size, 🔵 only for the sizes that were checked.

### 🟡 Partially checked — nothing guaranteed (1)

#### 🟡 [`Refines`](#refines) · behaves like the simple spec — Partially checked — nothing guaranteed

**What the formula actually checks:** `Abs!Spec`.

<sub>Partially checked — the model checker did not finish</sub>

- ⏳ `MoveImpl.cfg`: no violation in the 6 states explored, but the run stopped at a stuck state — sizes: `Values` = `{v1, v2}`: 2 values (v1, v2) - symbolic values; `NoValue` = `none`: a symbolic value, different from every other value

### ⚪ Not checked (1)

#### ⚪ [`VacuousClaim`](#refines) · behaves like the simple spec — Not checked

**What the formula actually checks:** `Vacuous!Spec`.

<sub>Not checked by any model</sub>

- ➖ `MoveImpl.cfg`: this model does not check it

### <a id="not-guaranteed"></a>What is NOT guaranteed

- ⚠️ Nothing that is checked or proved looks at [`src`](#var-src): a wrong value there would go unnoticed.
- ⚠️ Nothing that is checked or proved looks at [`dst`](#var-dst): a wrong value there would go unnoticed.
- ⚠️ Nothing that is checked or proved looks at [`phase`](#var-phase): a wrong value there would go unnoticed.
- ⚠️ Nothing checks that anything eventually happens: a system that simply stops would pass every check.

## <a id="verdict"></a>Verdict

> [!CAUTION]
> ❌ **6 problems need your attention**, plus 1 warning.
>
> - ❌ [No invariants are checked by this configuration](#finding-no-invariants)
> - ❌ [The system can get stuck: a state is reachable where no action can happen](#finding-tlc-deadlock)
> - ❌ [The proof of MoveImplProof is not complete](#finding-proof-incomplete-MoveImplProof)
> - ❌ [The proof of Refinement was skipped](#finding-proof-omitted-MoveImplProof-Refinement)
> - ❌ [In the claimed simple view AtomicMove, at can never change](#finding-refinement-constant-mapping-Vacuous-at)
> - ❌ [In the claimed simple view AtomicMove, value can never change](#finding-refinement-constant-mapping-Vacuous-value)
> - ⚠️ [Claims to behave like AtomicMove, but nothing checks it](#finding-refinement-unchecked-Vacuous)
>
> 🔎 The model checker found that the system can get completely stuck after exploring 6 distinct states; see [What went wrong](#wrong). It stops at the first failure, so other rules were only checked in the states explored before that.

## <a id="trust"></a>Can you trust this result?

Seven questions to ask before believing "all invariants hold" — answered from the evidence, not from anyone's say-so.

| # | Question |  | Answer |
|---:|:---|:---:|:---|
| 1 | <a id="trust-claim"></a>What exactly was checked, and by which tool? | ℹ️ | The model checker (TLC) explored 6 states of this one configuration: its guarantees hold only for these constant values, not for bigger systems. There is a proof, but it was not fully confirmed (see the proof question).<br>See: [The things in the system](#things) |
| 2 | <a id="trust-finished"></a>Did the check actually finish? | ❌ | TLC stopped at the first problem it found (see the counterexample). Nothing beyond that point was checked.<br>See: [The system can get stuck: a state is reachable where no action can happen](#finding-tlc-deadlock); [What went wrong](#wrong) |
| 3 | <a id="trust-vacuity"></a>Does every part of the model actually get exercised? | ✅ | Every action happens (2 actions) and every checked invariant condition occurs.<br>See: [What can happen](#happen) |
| 4 | <a id="trust-meaning"></a>Do the rules say what the design means? | ❔ | No sign that the rules are weaker than they look. Only you can judge whether each rule matches the English requirement - read the invariants in plain words.<br>See: [What must always be true](#always) |
| 5 | <a id="trust-proof"></a>Is the proof real? | ❌ | The proof is NOT established: The proof of MoveImplProof is not complete; The proof of Refinement was skipped.<br>See: [The proof of MoveImplProof is not complete](#finding-proof-incomplete-MoveImplProof); [The proof of Refinement was skipped](#finding-proof-omitted-MoveImplProof-Refinement); [Proofs](#proofs) |
| 6 | <a id="trust-model_vs_code"></a>Does the model match the code? | ℹ️ | Every result here is about the design as modeled, not about your implementation code. |
| 7 | <a id="trust-fairness"></a>What does the model assume about progress (fairness)? | ⚠️ | The model makes no fairness assumption and checks no progress property.<br>See: [What must eventually happen](#eventually) |
| 8 | <a id="trust-refinement"></a>Does it really behave like the simpler spec? | ❌ | The model claims (through `Abs`) to behave like AtomicMove (checked by MoveImpl.cfg; stated by theorem `Refinement`). The model claims (through `Vacuous`) to behave like AtomicMove, but nothing checks the claim; at and value of AtomicMove never change under the mapping, so the claim says nothing about them. Whether the claim holds is shown by the model-check run.<br>See: [This model claims to behave like a simpler spec](#refines) |

## <a id="refines"></a>This model claims to behave like a simpler spec: `AtomicMove` (through `Abs`)

> [!IMPORTANT]
> **Why this matters.** `MoveImpl` is the detailed design. `AtomicMove` is a much simpler description of what the system should look like from the outside. The claim is: *every* behavior of the detailed model, viewed through the mapping below, is a behavior the simple spec allows.
>
> So if the claim is checked and holds, the most important thing to review is the **simple spec**: do you agree that it describes what the system must do? The detailed model then inherits its guarantees.

❔ **Not established** — the model checker stopped at another failure first (see [What went wrong](#wrong)), so the claim was only checked up to that point

- The claim is written as [`Refines`](#def-Refines) (instance `Abs`).
- Checked as a model-checker property in: `MoveImpl.cfg`.
- Stated as a theorem: `Refinement`.
- ⚠️ The simple spec also promises progress (fairness), but the claim checked here does not include it: only *what may happen* is compared, not *that it eventually happens*.

*The model check did not establish the claim (deadlock).*

### The simple spec (`AtomicMove.tla`): what you need to agree with

> 💬 *Comment in the spec (written by its author, not verified):* The simple view: a value lives at the source until it moves, atomically, to the destination.

It keeps track of 2 things:

| Data | Type | What it holds | Starts as |
|---|---|---|---|
| <a id="abs-AtomicMove-var-at"></a>`at` |  |  | `"src"` |
| <a id="abs-AtomicMove-var-value"></a>`value` |  |  | `NoValue` |

Which steps change which data (solid arrows):

```mermaid
flowchart LR
    act_Write(["Write(v)"]):::action
    act_Move(["Move"]):::action
    var_at[("at")]:::variable
    var_value[("value")]:::variable
    act_Write --> var_value
    act_Move --> var_at
    act_Write -.- var_at
    linkStyle 2 stroke:#9ca3af,stroke-width:1px
    classDef action fill:#fef3c7,stroke:#b45309,color:#78350f
    classDef uncertain fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d
    classDef variable fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a
```

**What can happen in the simple spec** — in each step one of these 2 actions happens:

#### <a id="abs-AtomicMove-def-Write"></a>⚡ `Write(v)` · step

**What the formula actually does:** if [`at`](#abs-AtomicMove-var-at) equals `"src"`: [`value`](#abs-AtomicMove-var-value) becomes the chosen `v`

For some `v` in `Values`:

**When:**

- [`at`](#abs-AtomicMove-var-at) equals `"src"`

**Then:**

- [`value`](#abs-AtomicMove-var-value) becomes the chosen `v`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
Write(v) == at = "src" /\ value' = v /\ UNCHANGED at
```

</details>

#### <a id="abs-AtomicMove-def-Move"></a>⚡ `Move` · step

**What the formula actually does:** if [`at`](#abs-AtomicMove-var-at) equals `"src"`: [`at`](#abs-AtomicMove-var-at) becomes `"dst"`

**When:**

- [`at`](#abs-AtomicMove-var-at) equals `"src"`

**Then:**

- [`at`](#abs-AtomicMove-var-at) becomes `"dst"`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
Move == at = "src" /\ at' = "dst" /\ UNCHANGED value
```

</details>

### How the detailed model maps onto the simple spec

Each piece of the simple spec's state is *computed* from the detailed model's state. Arrows show which detailed data each simple-spec variable is computed from (purple boxes name the formula; dashed = the same variable under the same name).

```mermaid
flowchart LR
    subgraph grp_impl["Implementation: MoveImpl"]
        direction TB
        iv_phase["phase"]:::impl
        iv_dst["dst"]:::impl
        iv_src["src"]:::impl
    end
    subgraph grp_abs["Simple spec: AtomicMove"]
        direction TB
        av_at[("at")]:::abstract
        av_value[("value")]:::abstract
    end
    map_at{{"AbsAt"}}:::mapping
    iv_phase --> map_at
    map_at --> av_at
    map_value{{"AbsValue"}}:::mapping
    iv_dst --> map_value
    iv_phase --> map_value
    iv_src --> map_value
    map_value --> av_value
    classDef impl fill:#fef3c7,stroke:#b45309,color:#78350f
    classDef abstract fill:#dbeafe,stroke:#1d4ed8,stroke-width:2px,color:#1e3a8a
    classDef mapping fill:#f5f3ff,stroke:#6d28d9,color:#4c1d95
```

| Simple-spec variable | Computed from the detailed model as | Reads |
|---|---|---|
| [`at`](#abs-AtomicMove-var-at) | [`AbsAt`](#def-AbsAt), which is: if [`phase`](#var-phase) equals `"serving"` then `"src"`, otherwise `"dst"` | [`phase`](#var-phase) |
| [`value`](#abs-AtomicMove-var-value) | [`AbsValue`](#def-AbsValue), which is: if [`phase`](#var-phase) equals `"serving"` then [`src`](#var-src), otherwise [`dst`](#var-dst) | [`dst`](#var-dst), [`phase`](#var-phase), [`src`](#var-src) |

Constants passed through unchanged: `Values`, `NoValue`.

<details><summary>Show TLA+ of `AbsAt`</summary>

```tla
AbsAt == IF phase = "serving" THEN "src" ELSE "dst"
```

</details>

<details><summary>Show TLA+ of `AbsValue`</summary>

```tla
AbsValue == IF phase = "serving" THEN src ELSE dst
```

</details>

### Which detailed steps perform which simple steps

Each detailed step either performs one step of the simple spec or has **no visible effect** on it (internal bookkeeping, messages in flight, ...). Numbers count transitions found while exploring every reachable state.

```mermaid
flowchart LR
    subgraph grp_impl["Implementation steps"]
        direction TB
        ia_Send(["Send"]):::impl
        ia_Write(["Write"]):::impl
    end
    subgraph grp_abs["Simple-spec steps (AtomicMove)"]
        direction TB
        aa_Move(["Move"]):::abstract
        aa_Write(["Write"]):::abstract
    end
    invisible["no visible effect<br/>(simple spec unchanged)"]:::invisible
    ia_Send -->|"3"| aa_Move
    ia_Write -->|"4"| aa_Write
    ia_Write -.->|"2"| invisible
    classDef impl fill:#fef3c7,stroke:#b45309,color:#78350f
    classDef abstract fill:#dbeafe,stroke:#1d4ed8,stroke-width:2px,color:#1e3a8a
    classDef never fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d
    classDef invisible fill:#f3f4f6,stroke:#9ca3af,stroke-dasharray:3 3,color:#6b7280
```

## <a id="refines-Vacuous"></a>This model claims to behave like a simpler spec: `AtomicMove` (through `Vacuous`)

> [!IMPORTANT]
> **Why this matters.** `MoveImpl` is the detailed design. `AtomicMove` is a much simpler description of what the system should look like from the outside. The claim is: *every* behavior of the detailed model, viewed through the mapping below, is a behavior the simple spec allows.
>
> So if the claim is checked and holds, the most important thing to review is the **simple spec**: do you agree that it describes what the system must do? The detailed model then inherits its guarantees.

⚠️ **Nothing checks this claim** — it is only a statement in the spec

- The claim is written as [`VacuousClaim`](#def-VacuousClaim) (instance `Vacuous`).
- ⚠️ The simple spec also promises progress (fairness), but the claim checked here does not include it: only *what may happen* is compared, not *that it eventually happens*.

The simple spec `AtomicMove` is described [above](#refines).

### How the detailed model maps onto the simple spec

Each piece of the simple spec's state is *computed* from the detailed model's state. Arrows show which detailed data each simple-spec variable is computed from (purple boxes name the formula; dashed = the same variable under the same name).

```mermaid
flowchart LR
    subgraph grp_impl["Implementation: MoveImpl"]
        direction TB
    end
    subgraph grp_abs["Simple spec: AtomicMove"]
        direction TB
        av_at[("at")]:::abstract
        av_value[("value")]:::abstract
    end
    map_at{{"expression"}}:::mapping
    map_at --> av_at
    map_value{{"NoValue"}}:::mapping
    map_value --> av_value
    classDef impl fill:#fef3c7,stroke:#b45309,color:#78350f
    classDef abstract fill:#dbeafe,stroke:#1d4ed8,stroke-width:2px,color:#1e3a8a
    classDef mapping fill:#f5f3ff,stroke:#6d28d9,color:#4c1d95
```

| Simple-spec variable | Computed from the detailed model as | Reads |
|---|---|---|
| [`at`](#abs-AtomicMove-var-at) | `"src"` |  |
| [`value`](#abs-AtomicMove-var-value) | `NoValue` |  |

Constants passed through unchanged: `Values`, `NoValue`.

### Which detailed steps perform which simple steps

*Not computed yet: this needs a model-checker run of a setup that checks the claim.*

## <a id="design"></a>The design at a glance

### <a id="typical-run"></a>A typical run

A real behavior found by the model checker in which every step occurs at least once (one of the shortest). Read it top to bottom.

**What the simple spec `AtomicMove` sees** — 2 of 2 steps change its state; the rest are invisible to it. Step numbers match the detailed picture below.

```mermaid
flowchart LR
    a1["<b>Start</b><br/>at = #quot;src#quot;<br/>value = none"]:::start
    a2["step 2 (Write)<br/>value = v1"]:::step
    a1 -->|"Write"| a2
    a3["step 3 (Send)<br/>at = #quot;dst#quot;"]:::step
    a2 -->|"Move"| a3
    classDef start fill:#dcfce7,stroke:#15803d,color:#14532d
    classDef step fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a
```

```mermaid
sequenceDiagram
    participant shared as Shared state
    Note over shared: 2. Write<br/>src#58; none → v1
    Note over shared: 3. Send<br/>dst#58; none → v1<br/>phase#58; #quot;serving#quot; → #quot;done#quot;
```

<details><summary>The same run in words</summary>

1. Start: [`dst`](#var-dst) is `none`, [`phase`](#var-phase) is `"serving"`, [`src`](#var-src) is `none`.
2. [`Write`](#def-Write) (if [`phase`](#var-phase) equals `"serving"`: [`src`](#var-src) becomes the chosen `v`) happens: [`src`](#var-src) becomes `v1`.
3. [`Send`](#def-Send) (if [`phase`](#var-phase) equals `"serving"`: [`dst`](#var-dst) becomes [`src`](#var-src); [`phase`](#var-phase) becomes `"done"`) happens: [`dst`](#var-dst) becomes `v1`, [`phase`](#var-phase) becomes `"done"`.

</details>

### <a id="lifecycles"></a>How key values change over time

Every value each expression takes in any reachable state, and which steps move it from one value to another (exact: computed from all reachable states).

**`dst`**

```mermaid
stateDiagram-v2
    state "none" as v_none
    state "v1" as v_v1
    state "v2" as v_v2
    [*] --> v_none
    v_none --> v_v1 : Send
    v_none --> v_v2 : Send
```

**`phase`**

```mermaid
stateDiagram-v2
    state "#quot;serving#quot;" as v__serving_
    state "#quot;done#quot;" as v__done_
    [*] --> v__serving_
    v__serving_ --> v__done_ : Send
```

**`src`**

```mermaid
stateDiagram-v2
    state "none" as v_none
    state "v1" as v_v1
    state "v2" as v_v2
    [*] --> v_none
    v_none --> v_v1 : Write
    v_none --> v_v2 : Write
    v_v1 --> v_v2 : Write
    v_v2 --> v_v1 : Write
```

## <a id="describes"></a>What this model describes

### <a id="things"></a>The things in the system

The model is checked with these concrete sizes and values:

- `Values` = `{v1, v2}`: 2 values (v1, v2) - symbolic values
- `NoValue` = `none`: a symbolic value, different from every other value

### <a id="state"></a>What the system keeps track of

The model's state consists of 5 variables. Every step of the system changes some of them.

*How values are shown:* `[a, b]` is a list · `{a, b}` is a set (no order, no duplicates) · `{ k → v }` is a map (dictionary) · `{ field: value }` is a record (struct/object) · a bare name like `c1` is a named value from the model setup (like an enum constant).

#### <a id="var-src"></a>`src`

- **Starts as:** `NoValue`
- **Changed by:** [`Write`](#def-Write)
- **Checked by:** ⚠️ *no rule (other than its data shape) checks this value*

#### <a id="var-dst"></a>`dst`

- **Starts as:** `NoValue`
- **Changed by:** [`Send`](#def-Send)
- **Checked by:** ⚠️ *no rule (other than its data shape) checks this value*

#### <a id="var-phase"></a>`phase`

- **Starts as:** `"serving"`
- **Changed by:** [`Send`](#def-Send)
- **Checked by:** ⚠️ *no rule (other than its data shape) checks this value*

#### <a id="var-at"></a>`at`

- **Changed by:** ⚠️ *no action changes it — it keeps its initial value forever*

#### <a id="var-value"></a>`value`

- **Changed by:** ⚠️ *no action changes it — it keeps its initial value forever*

### <a id="interactions"></a>How the pieces interact

Rounded boxes are the things that can happen (actions); cylinders are the data the system keeps. A solid arrow means the action can **change** that data; a thin grey line means it only **reads** it. An action with no arrow to some data leaves it alone.

```mermaid
flowchart LR
    act_Write(["Write(v)"]):::action
    act_Send(["Send"]):::action
    var_src[("src")]:::variable
    var_dst[("dst")]:::variable
    var_phase[("phase")]:::variable
    var_at[("at")]:::variable
    var_value[("value")]:::variable
    act_Write --> var_src
    act_Send --> var_dst
    act_Send --> var_phase
    act_Write -.- var_phase
    act_Send -.- var_src
    linkStyle 3,4 stroke:#9ca3af,stroke-width:1px
    classDef action fill:#fef3c7,stroke:#b45309,color:#78350f
    classDef uncertain fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d
    classDef variable fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a
```

### Stages of `phase`

`phase` records which stage the system is in. Arrows show which action moves it from one stage to the next.

```mermaid
stateDiagram-v2
    state "done" as st_done
    state "serving" as st_serving
    [*] --> st_serving
    st_serving --> st_done : Send
    st_serving --> st_serving : Write
    st_done --> [*]
```

## <a id="always"></a>What must always be true

These are the safety rules (*invariants*): conditions that must hold in **every** state the system can reach. The model checker tries every possible order of events within the sizes of this setup and checks each rule in each state.

> [!WARNING]
> **This model states no rules at all.** Nothing is being checked about the system's behavior except that it does not crash.

## <a id="happen"></a>What can happen

The system moves in steps. In each step exactly **one** of these 2 actions happens; *When* lists what must be true for it to be possible, *Then* what it changes.

### <a id="def-Write"></a>⚡ `Write(v)` · step

**What the formula actually does:** if [`phase`](#var-phase) equals `"serving"`: [`src`](#var-src) becomes the chosen `v`

🔁 Happens — taken 6 times while exploring every reachable state

For some `v` in `Values`:

**When:**

- [`phase`](#var-phase) equals `"serving"`

**Then:**

- [`src`](#var-src) becomes the chosen `v`

Not mentioned by this action (their values are fixed by the definition that uses it, or are otherwise unconstrained — check the TLA+): [`at`](#var-at), [`value`](#var-value)

<details><summary>Show TLA+</summary>

```tla
Write(v) == phase = "serving" /\ src' = v /\ UNCHANGED <<dst, phase>>
```

</details>

### <a id="def-Send"></a>⚡ `Send` · step

**What the formula actually does:** if [`phase`](#var-phase) equals `"serving"`: [`dst`](#var-dst) becomes [`src`](#var-src); [`phase`](#var-phase) becomes `"done"`

🔁 Happens — taken 3 times while exploring every reachable state

**When:**

- [`phase`](#var-phase) equals `"serving"`

**Then:**

- [`dst`](#var-dst) becomes [`src`](#var-src)
- [`phase`](#var-phase) becomes `"done"`

Not mentioned by this action (their values are fixed by the definition that uses it, or are otherwise unconstrained — check the TLA+): [`at`](#var-at), [`value`](#var-value)

<details><summary>Show TLA+</summary>

```tla
Send == phase = "serving" /\ dst' = src /\ phase' = "done" /\ UNCHANGED src
```

</details>

## <a id="eventually"></a>What must eventually happen

These are *liveness* promises: things that must happen eventually, not in every single state.

### <a id="def-Refines"></a>⏳ `Refines` · over time — ⚠️ Unknown

**What the formula actually checks:** `Abs!Spec`.

⚠️ **Unknown** — the check stopped before this was established

**In plain English:**

- `Abs!Spec`

<details><summary>Show TLA+</summary>

```tla
Refines == Abs!Spec
```

</details>

> [!WARNING]
> **No fairness assumptions.** Without them the model allows the system to simply stop, so "eventually" promises cannot hold for a real reason.

🧱 The model checker also verifies that the system never gets completely stuck (a state where no action is possible).

## <a id="proofs"></a>Proofs

> [!NOTE]
> **How to read a proof.** The model checker tries one small setup (the sizes above). A proof checked by TLAPS covers **every possible size** — but only if every step is actually checked and nothing is skipped. Safety proofs usually have three parts:
>
> - **Base case** — the rule (strengthened if needed) holds at the start;
> - **Inductive step** — every possible step keeps it true;
> - **Wrap-up** — therefore it holds forever, so the rule you care about always holds.

### <a id="proofmod-MoveImplProof"></a>Proofs in `MoveImplProof` (`MoveImplProof.tla`)

Proof checker result for `MoveImplProof`: `All 0 obligation proved.` (TLAPS 290e5f0)

#### <a id="thm-MoveImplProof-Refinement"></a>📜 `Refinement` <sub>theorem</sub>

⚠️ **Steps skipped** — parts of the proof are OMITTED, so it is incomplete

**Claims:**

- If [`Spec`](#def-Spec) holds, then `Abs!Spec` holds

> [!WARNING]
> **Escape hatch:** part of this proof is skipped with `OMITTED`, so TLAPS accepts it without checking: the whole proof.

<details><summary>Proof outline</summary>

- ⚠️ **OMITTED (not checked)**

</details>

<details><summary>Show TLA+</summary>

```tla
THEOREM Refinement == Spec => Abs!Spec
  PROOF OMITTED
```

</details>

## <a id="wrong"></a>What went wrong

The model checker found this sequence of events (one of the shortest possible):

1. Start: [`dst`](#var-dst) is `none`, [`phase`](#var-phase) is `"serving"`, [`src`](#var-src) is `none`.
2. [`Send`](#def-Send) (if [`phase`](#var-phase) equals `"serving"`: [`dst`](#var-dst) becomes [`src`](#var-src); [`phase`](#var-phase) becomes `"done"`) happens: [`phase`](#var-phase) becomes `"done"`.

*How values are shown:* `[a, b]` is a list · `{a, b}` is a set (no order, no duplicates) · `{ k → v }` is a map (dictionary) · `{ field: value }` is a record (struct/object) · a bare name like `c1` is a named value from the model setup (like an enum constant).

<details><summary>The run as tables (start state, then what each step changed)</summary>

**Step 1 — start**

| Variable | Type | Value |
|---|---|---|
| [`dst`](#var-dst) | `name` *(inferred)* | `none` |
| [`phase`](#var-phase) | `string` *(inferred)* | `"serving"` |
| [`src`](#var-src) | `name` *(inferred)* | `none` |

**Step 2 — [`Send`](#def-Send)**

| Variable | Type | Before | After |
|---|---|---|---|
| [`phase`](#var-phase) | `string` *(inferred)* | `"serving"` | `"done"` |

**Full state at the end (step 2)**

| Variable | Type | Value |
|---|---|---|
| [`dst`](#var-dst) | `name` *(inferred)* | `none` |
| [`phase`](#var-phase) | `string` *(inferred)* | `"done"` |
| [`src`](#var-src) | `name` *(inferred)* | `none` |

</details>

**What the simple spec `AtomicMove` sees** — 1 of 1 steps change its state; the rest are invisible to it. Step numbers match the detailed picture below.

```mermaid
flowchart LR
    a1["<b>Start</b><br/>at = #quot;src#quot;<br/>value = none"]:::start
    a2["step 2 (Send)<br/>at = #quot;dst#quot;"]:::step
    a1 -->|"Move"| a2
    classDef start fill:#dcfce7,stroke:#15803d,color:#14532d
    classDef step fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a
```

The same run as a picture (who sends what to whom; notes show each participant's own changes):

```mermaid
sequenceDiagram
    participant shared as Shared state
    Note over shared: 2. Send<br/>phase#58; #quot;serving#quot; → #quot;done#quot;
```

**In this state no action is possible: the system is stuck.**

<details><summary>Show the raw states</summary>

```text
1: <Initial predicate>
/\ dst = none
/\ phase = "serving"
/\ src = none

2: <Send line 10, col 9 to line 10, col 75 of module MoveImpl>
/\ dst = none
/\ phase = "done"
/\ src = none
```

</details>

## <a id="limits"></a>What this check does not cover

- **Only the sizes of this setup are explored** (see [The things in the system](#things)). A bug that needs more processes, messages or steps than that will not be found.
- **Data no rule checks:** [`src`](#var-src), [`dst`](#var-dst), [`phase`](#var-phase), [`at`](#var-at), [`value`](#var-value). Wrong values here would go unnoticed.
- **The model is not the code.** Even a fully checked model only shows the *design* is consistent; whether your implementation follows it is a separate question.

## <a id="findings"></a>All findings

### <a id="finding-no-invariants"></a>❌ No invariants are checked by this configuration

The configuration lists no INVARIANT, so this run only explores the states (and checks the listed properties); it does not verify any safety rule of the design.

### <a id="finding-tlc-deadlock"></a>❌ The system can get stuck: a state is reachable where no action can happen

The model checker found a behavior of 2 states ending in a state with no possible next step.

### <a id="finding-proof-incomplete-MoveImplProof"></a>❌ The proof of MoveImplProof is not complete

tlapm reported "All 0 obligation proved.", but 1 step are skipped (OMITTED) or have no proof at all - tlapm treats those as true without checking.

### <a id="finding-proof-omitted-MoveImplProof-Refinement"></a>❌ The proof of Refinement was skipped

The whole proof of `Refinement` is marked OMITTED: it is accepted without being checked.

About: `Refinement`

### <a id="finding-refinement-constant-mapping-Vacuous-at"></a>❌ In the claimed simple view AtomicMove, at can never change

at of AtomicMove is computed as `"src"`, which does not depend on any variable of the model. That part of the simple spec never changes, so the claim says nothing about it.

About: [`at`](#var-at)

### <a id="finding-refinement-constant-mapping-Vacuous-value"></a>❌ In the claimed simple view AtomicMove, value can never change

value of AtomicMove is computed as `NoValue`, which does not depend on any variable of the model. That part of the simple spec never changes, so the claim says nothing about it.

About: [`value`](#var-value)

### <a id="finding-refinement-unchecked-Vacuous"></a>⚠️ Claims to behave like AtomicMove, but nothing checks it

The model maps its state onto AtomicMove ([`VacuousClaim`](#def-VacuousClaim)), but no configuration lists the claim as a PROPERTY and no theorem states it. Until it is checked, the simple spec says nothing about this model.

About: [`VacuousClaim`](#def-VacuousClaim)

### <a id="finding-mutation-skipped"></a>ℹ️ No planted-bug tests were run

Reason: mutation tests need a model check that finished without errors.

### <a id="finding-refinement-fairness-Abs"></a>ℹ️ The claim covers only the safety part of AtomicMove

AtomicMove has fairness conditions (things that must eventually happen), but the claim refers to `Abs!Spec`, which does not include them. So the model is not claimed to make the same progress as AtomicMove.

### <a id="finding-refinement-fairness-Vacuous"></a>ℹ️ The claim covers only the safety part of AtomicMove

AtomicMove has fairness conditions (things that must eventually happen), but the claim refers to `Vacuous!Spec`, which does not include them. So the model is not claimed to make the same progress as AtomicMove.

### <a id="finding-checked-summary"></a>✅ What this configuration checks

Starting from the behavior [`Spec`](#def-Spec), the model checker verifies 1 property ([`Refines`](#def-Refines)).

About: [`Refines`](#def-Refines)

## <a id="terms"></a>Terms used in this model

Helper definitions that the rules and actions above refer to.

### <a id="def-AbsAt"></a>What `AbsAt` means

> 💬 *Comment in the spec (written by its author, not verified):* Where the value is, as seen by a user.

- If [`phase`](#var-phase) equals `"serving"` then `"src"`, otherwise `"dst"`

<details><summary>Show TLA+</summary>

```tla
AbsAt == IF phase = "serving" THEN "src" ELSE "dst"
```

</details>

### <a id="def-AbsValue"></a>What `AbsValue` means

> 💬 *Comment in the spec (written by its author, not verified):* The value a user would read.

- If [`phase`](#var-phase) equals `"serving"` then [`src`](#var-src), otherwise [`dst`](#var-dst)

<details><summary>Show TLA+</summary>

```tla
AbsValue == IF phase = "serving" THEN src ELSE dst
```

</details>

### <a id="def-VacuousClaim"></a>What `VacuousClaim` means

- `Vacuous!Spec`

<details><summary>Show TLA+</summary>

```tla
VacuousClaim == Vacuous!Spec
```

</details>

### <a id="def-Spec"></a>What `Spec` means

- All of the following hold:
  - [`Init`](#def-Init)
  - Every step is either [`Next`](#def-Next) or leaves `vars` unchanged

**Terms used:** [`Init`](#def-Init), [`Next`](#def-Next)

<details><summary>Show TLA+</summary>

```tla
Spec == Init /\ [][Next]_vars
```

</details>

### <a id="def-Init"></a>What `Init` means

- [`src`](#var-src) equals `NoValue`, [`dst`](#var-dst) equals `NoValue`, and [`phase`](#var-phase) equals `"serving"` all hold

<details><summary>Show TLA+</summary>

```tla
Init == src = NoValue /\ dst = NoValue /\ phase = "serving"
```

</details>

### <a id="def-Next"></a>What `Next` means

- At least one of the following holds:
  - There is some `v` in `Values` such that [`Write`](#def-Write)(`v`)
  - [`Send`](#def-Send)

**Terms used:** [`Send`](#def-Send), [`Write`](#def-Write)

<details><summary>Show TLA+</summary>

```tla
Next == (\E v \in Values : Write(v)) \/ Send
```

</details>

## <a id="appendix"></a>Appendix

The complete technical reference (every definition with its TLA+, diagrams of the next-state relation and call graph) is in [MoveImpl.md](MoveImpl.md).
