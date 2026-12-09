# Reviewer's guide: `DieHard`

Model `DieHard` — setup **default** (`DieHard.cfg`)

This guide explains, in plain English, what this model describes and which rules it promises. It is generated mechanically from the specification (no AI): every sentence comes from a fixed rule, and anything without a rule is shown as the original code. Click **Show TLA+** to see the exact source behind any card.

**Contents:** [What is guaranteed](#guarantees) · [Verdict](#verdict) · [Can you trust this result?](#trust) · [The design at a glance](#design) · [What this model describes](#describes) · [What must always be true](#always) · [What can happen](#happen) · [What must eventually happen](#eventually) · [What went wrong](#wrong) · [What this check does not cover](#limits) · [All findings](#findings) · [Terms used](#terms)

## <a id="guarantees"></a>What is guaranteed about this system

Every rule the model states, grouped by how strongly it is established: 🟢 Proved for every size · 🔵 Checked in every state of this setup · 🟡 Partially checked — nothing guaranteed · 🔴 Broken · ⚪ Not checked. Only 🟢 and 🔵 are real guarantees; 🟢 holds for systems of **any** size, 🔵 only for the sizes that were checked.

### 🔴 Broken (1)

#### 🔴 [`NotSolved`](#def-NotSolved) · always true — Broken

**What the formula actually checks:** [`big`](#var-big) does not equal `4`.

<sub>Broken in DieHard</sub>

- ❌ `DieHard.cfg`: broken after 6 steps from the start

### 🟡 Partially checked — nothing guaranteed (1)

#### 🟡 [`TypeOK`](#def-TypeOK) · data shape — Partially checked — nothing guaranteed

**What the formula actually checks:** [`big`](#var-big) is a number from `0` to `5`, and [`small`](#var-small) is a number from `0` to `3`.

<sub>Partially checked — the model checker did not finish</sub>

- ⏳ `DieHard.cfg`: no violation in the 14 states explored, but the run stopped at a violation of NotSolved

### <a id="not-guaranteed"></a>What is NOT guaranteed

- ⚠️ Nothing that is checked or proved looks at [`big`](#var-big): a wrong value there would go unnoticed.
- ⚠️ Nothing that is checked or proved looks at [`small`](#var-small): a wrong value there would go unnoticed.
- ⚠️ Nothing checks that anything eventually happens: a system that simply stops would pass every check.

## <a id="verdict"></a>Verdict

> [!CAUTION]
> ❌ **1 problem needs your attention**, plus 1 warning.
>
> - ❌ [Invariant NotSolved is violated](#finding-tlc-invariant-violated-NotSolved)
> - ⚠️ [Nothing checks small](#finding-unchecked-variable-small)
>
> 🔎 The model checker found that rule `NotSolved` is broken after exploring 14 distinct states; see [What went wrong](#wrong). It stops at the first failure, so other rules were only checked in the states explored before that.

## <a id="trust"></a>Can you trust this result?

Seven questions to ask before believing "all invariants hold" — answered from the evidence, not from anyone's say-so.

| # | Question |  | Answer |
|---:|:---|:---:|:---|
| 1 | <a id="trust-claim"></a>What exactly was checked, and by which tool? | ℹ️ | The model checker (TLC) explored 14 states of this one configuration: its guarantees hold only for these constant values, not for bigger systems. Nothing was proved: there is no TLAPS proof for this spec.<br>See: [The things in the system](#things) |
| 2 | <a id="trust-finished"></a>Did the check actually finish? | ❌ | TLC stopped at the first problem it found (see the counterexample). Nothing beyond that point was checked.<br>See: [Invariant NotSolved is violated](#finding-tlc-invariant-violated-NotSolved); [What went wrong](#wrong) |
| 3 | <a id="trust-vacuity"></a>Does every part of the model actually get exercised? | ✅ | Every action happens (6 actions) and every checked invariant condition occurs.<br>See: [What can happen](#happen) |
| 4 | <a id="trust-meaning"></a>Do the rules say what the design means? | ⚠️ | Some rules may not say what the design needs: planted bugs that go unnoticed, unchecked state, or predicates that look like rules but are not checked. Only you can judge whether each rule matches the English requirement - read the invariants in plain words.<br>See: [Nothing checks small](#finding-unchecked-variable-small); [What must always be true](#always) |
| 5 | <a id="trust-proof"></a>Is the proof real? | ℹ️ | There is no proof; only model checking was done. |
| 6 | <a id="trust-model_vs_code"></a>Does the model match the code? | ℹ️ | Every result here is about the design as modeled, not about your implementation code. |
| 7 | <a id="trust-fairness"></a>What does the model assume about progress (fairness)? | ℹ️ | The model makes no fairness assumption and checks no progress property.<br>See: [What must eventually happen](#eventually) |

## <a id="design"></a>The design at a glance

### <a id="typical-run"></a>A typical run

A real behavior found by the model checker in which every step occurs at least once (one of the shortest). Read it top to bottom.

```mermaid
sequenceDiagram
    participant shared as Shared state
    Note over shared: 2. FillSmall<br/>small#58; 0 → 3
    Note over shared: 3. FillBig<br/>big#58; 0 → 5
    Note over shared: 4. EmptySmall<br/>small#58; 3 → 0
    Note over shared: 5. BigToSmall<br/>big#58; 5 → 2<br/>small#58; 0 → 3
    Note over shared: 6. EmptyBig<br/>big#58; 2 → 0
    Note over shared: 7. SmallToBig<br/>big#58; 0 → 3<br/>small#58; 3 → 0
```

<details><summary>The same run in words</summary>

1. Start: [`big`](#var-big) is `0`, [`small`](#var-small) is `0`.
2. [`FillSmall`](#def-FillSmall) ([`small`](#var-small) becomes `3`) happens: [`small`](#var-small) becomes `3`.
3. [`FillBig`](#def-FillBig) ([`big`](#var-big) becomes `5`) happens: [`big`](#var-big) becomes `5`.
4. [`EmptySmall`](#def-EmptySmall) ([`small`](#var-small) becomes `0`) happens: [`small`](#var-small) becomes `0`.
5. [`BigToSmall`](#def-BigToSmall) (If) happens: [`big`](#var-big) becomes `2`, [`small`](#var-small) becomes `3`.
6. [`EmptyBig`](#def-EmptyBig) ([`big`](#var-big) becomes `0`) happens: [`big`](#var-big) becomes `0`.
7. [`SmallToBig`](#def-SmallToBig) (If) happens: [`big`](#var-big) becomes `3`, [`small`](#var-small) becomes `0`.

</details>

### <a id="lifecycles"></a>How key values change over time

Every value each expression takes in any reachable state, and which steps move it from one value to another (exact: computed from all reachable states).

**`big`**

```mermaid
stateDiagram-v2
    state "0" as v_0
    state "5" as v_5
    state "3" as v_3
    state "2" as v_2
    state "1" as v_1
    state "4" as v_4
    [*] --> v_0
    v_0 --> v_5 : FillBig
    v_0 --> v_3 : SmallToBig
    v_0 --> v_2 : SmallToBig
    v_0 --> v_1 : SmallToBig
    v_5 --> v_0 : EmptyBig
    v_5 --> v_3 : BigToSmall
    v_5 --> v_2 : BigToSmall
    v_5 --> v_4 : BigToSmall
    v_3 --> v_0 : BigToSmall, EmptyBig
    v_3 --> v_5 : FillBig, SmallToBig
    v_2 --> v_0 : BigToSmall, EmptyBig
    v_2 --> v_5 : FillBig, SmallToBig
    v_1 --> v_0 : BigToSmall, EmptyBig
    v_1 --> v_5 : FillBig
    v_1 --> v_4 : SmallToBig
    v_4 --> v_0 : EmptyBig
    v_4 --> v_5 : FillBig, SmallToBig
    v_4 --> v_1 : BigToSmall
```

**`small`**

```mermaid
stateDiagram-v2
    state "0" as v_0
    state "3" as v_3
    state "1" as v_1
    state "2" as v_2
    [*] --> v_0
    v_0 --> v_3 : BigToSmall, FillSmall
    v_0 --> v_1 : BigToSmall
    v_0 --> v_2 : BigToSmall
    v_3 --> v_0 : EmptySmall, SmallToBig
    v_3 --> v_1 : SmallToBig
    v_3 --> v_2 : SmallToBig
    v_1 --> v_0 : EmptySmall, SmallToBig
    v_1 --> v_3 : BigToSmall, FillSmall
    v_2 --> v_0 : EmptySmall, SmallToBig
    v_2 --> v_3 : BigToSmall, FillSmall
```

## <a id="describes"></a>What this model describes

### <a id="things"></a>The things in the system

The model has no size parameters to configure: everything it describes is fixed in the specification itself.

### <a id="state"></a>What the system keeps track of

The model's state consists of 2 variables. Every step of the system changes some of them.

*How values are shown:* `[a, b]` is a list · `{a, b}` is a set (no order, no duplicates) · `{ k → v }` is a map (dictionary) · `{ field: value }` is a record (struct/object) · a bare name like `c1` is a named value from the model setup (like an enum constant).

#### <a id="var-big"></a>`big`

- **Meaning:** A classic puzzle
- **Type:** `number (0..5)`
- **Kind of value:** a number from `0` to `5`
- **Starts as:** `0`
- **Changed by:** [`BigToSmall`](#def-BigToSmall), [`EmptyBig`](#def-EmptyBig), [`FillBig`](#def-FillBig), [`SmallToBig`](#def-SmallToBig)
- **Checked by:** [`NotSolved`](#def-NotSolved)

#### <a id="var-small"></a>`small`

- **Meaning:** A classic puzzle
- **Type:** `number (0..3)`
- **Kind of value:** a number from `0` to `3`
- **Starts as:** `0`
- **Changed by:** [`BigToSmall`](#def-BigToSmall), [`EmptySmall`](#def-EmptySmall), [`FillSmall`](#def-FillSmall), [`SmallToBig`](#def-SmallToBig)
- **Checked by:** ⚠️ *no rule (other than its data shape) checks this value*

### <a id="interactions"></a>How the pieces interact

Rounded boxes are the things that can happen (actions); cylinders are the data the system keeps. A solid arrow means the action can **change** that data. An action with no arrow to some data leaves it alone.

```mermaid
flowchart LR
    act_FillSmall(["FillSmall"]):::action
    act_FillBig(["FillBig"]):::action
    act_EmptySmall(["EmptySmall"]):::action
    act_EmptyBig(["EmptyBig"]):::action
    act_SmallToBig(["SmallToBig"]):::action
    act_BigToSmall(["BigToSmall"]):::action
    var_big[("big")]:::variable
    var_small[("small")]:::variable
    act_FillSmall --> var_small
    act_FillBig --> var_big
    act_EmptySmall --> var_small
    act_EmptyBig --> var_big
    act_SmallToBig --> var_big
    act_SmallToBig --> var_small
    act_BigToSmall --> var_big
    act_BigToSmall --> var_small
    classDef action fill:#fef3c7,stroke:#b45309,color:#78350f
    classDef uncertain fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d
    classDef variable fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a
```

## <a id="always"></a>What must always be true

These are the safety rules (*invariants*): conditions that must hold in **every** state the system can reach. The model checker tries every possible order of events within the sizes of this setup and checks each rule in each state.

### <a id="def-NotSolved"></a>🛡️ `NotSolved` · always true — ❌ Broken

**What the formula actually checks:** [`big`](#var-big) does not equal `4`.

❌ **Broken** — see [What went wrong](#wrong)

**In plain English:**

- [`big`](#var-big) does not equal `4`

**Data it looks at:** [`big`](#var-big)

**Actions that could break it** (they change that data): [`FillBig`](#def-FillBig), [`EmptyBig`](#def-EmptyBig), [`SmallToBig`](#def-SmallToBig), [`BigToSmall`](#def-BigToSmall)

❌ [Invariant NotSolved is violated](#finding-tlc-invariant-violated-NotSolved)

<details><summary>Show TLA+</summary>

```tla
NotSolved == big /= 4
```

</details>

### <a id="data-shapes"></a>Data shapes

These rules only check that every value has the expected form (for example "a number between 0 and 5"). They catch modelling slips, not design bugs.

#### <a id="def-TypeOK"></a>🛡️ `TypeOK` · data shape — 🟡 Not broken before the check stopped

**What the formula actually checks:** [`big`](#var-big) is a number from `0` to `5`, and [`small`](#var-small) is a number from `0` to `3`.

⚠️ **Not broken before the check stopped** at another failure (14 states explored)

**In plain English:**

- [`big`](#var-big) is a number from `0` to `5`, and [`small`](#var-small) is a number from `0` to `3`

**Data it looks at:** [`big`](#var-big), [`small`](#var-small)

**Actions that could break it** (they change that data): [`FillSmall`](#def-FillSmall), [`FillBig`](#def-FillBig), [`EmptySmall`](#def-EmptySmall), [`EmptyBig`](#def-EmptyBig), [`SmallToBig`](#def-SmallToBig), [`BigToSmall`](#def-BigToSmall)

<details><summary>Show TLA+</summary>

```tla
TypeOK == big \in 0..5 /\ small \in 0..3
```

</details>

## <a id="happen"></a>What can happen

The system moves in steps. In each step exactly **one** of these 6 actions happens; *When* lists what must be true for it to be possible, *Then* what it changes.

### <a id="def-FillSmall"></a>⚡ `FillSmall` · step

**What the formula actually does:** [`small`](#var-small) becomes `3`

🔁 Happens — taken 16 times while exploring every reachable state

**When:**

- it is always possible

**Then:**

- [`small`](#var-small) becomes `3`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
FillSmall == small' = 3 /\ big' = big
```

</details>

### <a id="def-FillBig"></a>⚡ `FillBig` · step

**What the formula actually does:** [`big`](#var-big) becomes `5`

🔁 Happens — taken 16 times while exploring every reachable state

**When:**

- it is always possible

**Then:**

- [`big`](#var-big) becomes `5`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
FillBig == big' = 5 /\ small' = small
```

</details>

### <a id="def-EmptySmall"></a>⚡ `EmptySmall` · step

**What the formula actually does:** [`small`](#var-small) becomes `0`

🔁 Happens — taken 16 times while exploring every reachable state

**When:**

- it is always possible

**Then:**

- [`small`](#var-small) becomes `0`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
EmptySmall == small' = 0 /\ big' = big
```

</details>

### <a id="def-EmptyBig"></a>⚡ `EmptyBig` · step

**What the formula actually does:** [`big`](#var-big) becomes `0`

🔁 Happens — taken 16 times while exploring every reachable state

**When:**

- it is always possible

**Then:**

- [`big`](#var-big) becomes `0`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
EmptyBig == big' = 0 /\ small' = small
```

</details>

### <a id="def-SmallToBig"></a>⚡ `SmallToBig` · step

**What the formula actually does:** If

🔁 Happens — taken 16 times while exploring every reachable state

**When:**

- it is always possible

**Then:**

- **If** [`big`](#var-big) + [`small`](#var-small) is at most `5` **then** [`big`](#var-big) increases by [`small`](#var-small), and the new value of [`small`](#var-small) equals `0`, **otherwise** the new value of [`big`](#var-big) equals `5`, and [`small`](#var-small) decreases by `5` - [`big`](#var-big)

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
SmallToBig == IF big + small =< 5 THEN big' = big + small /\ small' = 0
              ELSE big' = 5 /\ small' = small - (5 - big)
```

</details>

### <a id="def-BigToSmall"></a>⚡ `BigToSmall` · step

**What the formula actually does:** If

🔁 Happens — taken 16 times while exploring every reachable state

**When:**

- it is always possible

**Then:**

- **If** [`big`](#var-big) + [`small`](#var-small) is at most `3` **then** the new value of [`big`](#var-big) equals `0`, and the new value of [`small`](#var-small) equals [`big`](#var-big) + [`small`](#var-small), **otherwise** the new value of [`big`](#var-big) equals [`small`](#var-small) - (`3` - [`big`](#var-big)), and the new value of [`small`](#var-small) equals `3`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
BigToSmall == IF big + small =< 3 THEN big' = 0 /\ small' = big + small
              ELSE big' = small - (3 - big) /\ small' = 3
```

</details>

## <a id="eventually"></a>What must eventually happen

> [!WARNING]
> **This model promises nothing about progress.** It only checks that bad things never happen. A system that does nothing at all — or gets stuck waiting forever — would pass every rule above. If your design requires that requests are eventually answered or work eventually finishes, this model does not check that.

🧱 The model checker also verifies that the system never gets completely stuck (a state where no action is possible).

## <a id="wrong"></a>What went wrong

The model checker found this sequence of events (one of the shortest possible):

1. Start: [`big`](#var-big) is `0`, [`small`](#var-small) is `0`.
2. [`FillBig`](#def-FillBig) ([`big`](#var-big) becomes `5`) happens: [`big`](#var-big) becomes `5`.
3. [`BigToSmall`](#def-BigToSmall) (If) happens: [`big`](#var-big) becomes `2`, [`small`](#var-small) becomes `3`.
4. [`EmptySmall`](#def-EmptySmall) ([`small`](#var-small) becomes `0`) happens: [`small`](#var-small) becomes `0`.
5. [`BigToSmall`](#def-BigToSmall) happens: [`big`](#var-big) becomes `0`, [`small`](#var-small) becomes `2`.
6. [`FillBig`](#def-FillBig) happens: [`big`](#var-big) becomes `5`.
7. [`BigToSmall`](#def-BigToSmall) happens: [`big`](#var-big) becomes `4`, [`small`](#var-small) becomes `3`.

*How values are shown:* `[a, b]` is a list · `{a, b}` is a set (no order, no duplicates) · `{ k → v }` is a map (dictionary) · `{ field: value }` is a record (struct/object) · a bare name like `c1` is a named value from the model setup (like an enum constant).

<details><summary>The run as tables (start state, then what each step changed)</summary>

**Step 1 — start**

| Variable | Type | Value |
|---|---|---|
| [`big`](#var-big) | `number (0..5)` | `0` |
| [`small`](#var-small) | `number (0..3)` | `0` |

**Step 2 — [`FillBig`](#def-FillBig)**

| Variable | Type | Before | After |
|---|---|---|---|
| [`big`](#var-big) | `number (0..5)` | `0` | `5` |

**Step 3 — [`BigToSmall`](#def-BigToSmall)**

| Variable | Type | Before | After |
|---|---|---|---|
| [`big`](#var-big) | `number (0..5)` | `5` | `2` |
| [`small`](#var-small) | `number (0..3)` | `0` | `3` |

**Step 4 — [`EmptySmall`](#def-EmptySmall)**

| Variable | Type | Before | After |
|---|---|---|---|
| [`small`](#var-small) | `number (0..3)` | `3` | `0` |

**Step 5 — [`BigToSmall`](#def-BigToSmall)**

| Variable | Type | Before | After |
|---|---|---|---|
| [`big`](#var-big) | `number (0..5)` | `2` | `0` |
| [`small`](#var-small) | `number (0..3)` | `0` | `2` |

**Step 6 — [`FillBig`](#def-FillBig)**

| Variable | Type | Before | After |
|---|---|---|---|
| [`big`](#var-big) | `number (0..5)` | `0` | `5` |

**Step 7 — [`BigToSmall`](#def-BigToSmall)**

| Variable | Type | Before | After |
|---|---|---|---|
| [`big`](#var-big) | `number (0..5)` | `5` | `4` |
| [`small`](#var-small) | `number (0..3)` | `2` | `3` |

**Full state at the end (step 7)**

| Variable | Type | Value |
|---|---|---|
| [`big`](#var-big) | `number (0..5)` | `4` |
| [`small`](#var-small) | `number (0..3)` | `3` |

</details>

The same run as a picture (who sends what to whom; notes show each participant's own changes):

```mermaid
sequenceDiagram
    participant shared as Shared state
    Note over shared: 2. FillBig<br/>big#58; 0 → 5
    Note over shared: 3. BigToSmall<br/>big#58; 5 → 2<br/>small#58; 0 → 3
    Note over shared: 4. EmptySmall<br/>small#58; 3 → 0
    Note over shared: 5. BigToSmall<br/>big#58; 2 → 0<br/>small#58; 0 → 2
    Note over shared: 6. FillBig<br/>big#58; 0 → 5
    Note over shared: 7. BigToSmall<br/>big#58; 5 → 4<br/>small#58; 2 → 3
```

**Now the rule [`NotSolved`](#def-NotSolved) is false.**

Which parts of the rule fail in this last state:

- ❌ **false**: [`big`](#var-big) does not equal `4`

<details><summary>Show the raw states</summary>

```text
1: <Initial predicate>
/\ big = 0
/\ small = 0

2: <FillBig line 8, col 12 to line 8, col 37 of module DieHard>
/\ big = 5
/\ small = 0

3: <BigToSmall line 13, col 15 to line 14, col 57 of module DieHard>
/\ big = 2
/\ small = 3

4: <EmptySmall line 9, col 15 to line 9, col 38 of module DieHard>
/\ big = 2
/\ small = 0

5: <BigToSmall line 13, col 15 to line 14, col 57 of module DieHard>
/\ big = 0
/\ small = 2

6: <FillBig line 8, col 12 to line 8, col 37 of module DieHard>
/\ big = 5
/\ small = 2

7: <BigToSmall line 13, col 15 to line 14, col 57 of module DieHard>
/\ big = 4
/\ small = 3
```

</details>

## <a id="limits"></a>What this check does not cover

- **Only the sizes written into the specification are explored** (for example the number of processes). A bug that needs a bigger system will not be found.
- **Data no rule checks:** [`small`](#var-small). Wrong values here would go unnoticed.
- **No progress promises:** the check would pass even if nothing ever happened.
- **The model is not the code.** Even a fully checked model only shows the *design* is consistent; whether your implementation follows it is a separate question.

## <a id="findings"></a>All findings

### <a id="finding-tlc-invariant-violated-NotSolved"></a>❌ Invariant NotSolved is violated

The model checker found a behavior of 7 states that breaks [`NotSolved`](#def-NotSolved).

About: [`NotSolved`](#def-NotSolved)

### <a id="finding-unchecked-variable-small"></a>⚠️ Nothing checks small

No checked invariant or property (other than the type check) looks at [`small`](#var-small). If it held a wrong value, no check would notice.

About: [`small`](#var-small)

### <a id="finding-mutation-skipped"></a>ℹ️ No planted-bug tests were run

Reason: mutation tests need a model check that finished without errors.

### <a id="finding-no-temporal-properties"></a>ℹ️ Only checks that nothing bad happens, not that anything good eventually happens

No PROPERTY is listed, so progress (e.g. "every request is eventually answered") is not checked. A model where nothing ever happens can still pass all invariants.

### <a id="finding-checked-summary"></a>✅ What this configuration checks

Starting from [`Init`](#def-Init) and taking [`Next`](#def-Next) steps, the model checker verifies 2 invariants ([`TypeOK`](#def-TypeOK) and [`NotSolved`](#def-NotSolved)).

About: [`TypeOK`](#def-TypeOK), [`NotSolved`](#def-NotSolved)

## <a id="terms"></a>Terms used in this model

Helper definitions that the rules and actions above refer to.

### <a id="def-Init"></a>What `Init` means

- [`big`](#var-big) equals `0`, and [`small`](#var-small) equals `0`

<details><summary>Show TLA+</summary>

```tla
Init == big = 0 /\ small = 0
```

</details>

### <a id="def-Next"></a>What `Next` means

- At least one of [`FillSmall`](#def-FillSmall), [`FillBig`](#def-FillBig), [`EmptySmall`](#def-EmptySmall), [`EmptyBig`](#def-EmptyBig), [`SmallToBig`](#def-SmallToBig), or [`BigToSmall`](#def-BigToSmall) holds

**Terms used:** [`BigToSmall`](#def-BigToSmall), [`EmptyBig`](#def-EmptyBig), [`EmptySmall`](#def-EmptySmall), [`FillBig`](#def-FillBig), [`FillSmall`](#def-FillSmall), [`SmallToBig`](#def-SmallToBig)

<details><summary>Show TLA+</summary>

```tla
Next == FillSmall \/ FillBig \/ EmptySmall \/ EmptyBig \/ SmallToBig \/ BigToSmall
```

</details>

## <a id="appendix"></a>Appendix

The complete technical reference (every definition with its TLA+, diagrams of the next-state relation and call graph) is in [DieHard.md](DieHard.md).
