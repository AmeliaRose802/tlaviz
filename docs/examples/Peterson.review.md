# Reviewer's guide: `Peterson`

Model `Peterson` — setup **default** (`Peterson.cfg`)

This guide explains, in plain English, what this model describes and which rules it promises. It is generated mechanically from the specification (no AI): every sentence comes from a fixed rule, and anything without a rule is shown as the original code. Click **Show TLA+** to see the exact source behind any card.

> Peterson's mutual exclusion algorithm for two processes, in PlusCal.

**Contents:** [What is guaranteed](#guarantees) · [Verdict](#verdict) · [Can you trust this result?](#trust) · [The design at a glance](#design) · [What this model describes](#describes) · [What must always be true](#always) · [Would the checks notice a bug?](#mutations) · [What can happen](#happen) · [What must eventually happen](#eventually) · [What this check does not cover](#limits) · [All findings](#findings) · [Terms used](#terms)

## <a id="guarantees"></a>What is guaranteed about this system

Every rule the model states, grouped by how strongly it is established: 🟢 Proved for every size · 🔵 Checked in every state of this setup · 🟡 Partially checked — nothing guaranteed · 🔴 Broken · ⚪ Not checked. Only 🟢 and 🔵 are real guarantees; 🟢 holds for systems of **any** size, 🔵 only for the sizes that were checked.

### 🔵 Checked in every state of this setup (2)

#### 🔵 [`Liveness`](#def-Liveness) · over time — Checked in every state of this setup

Every process that wants to enter eventually does. *(author's description, unverified)*

**What the formula actually checks:** For every `p` in {`0`, `1`}, whenever [`pc[p]`](#var-pc) equals `"a1"`, eventually [`pc[p]`](#var-pc) equals `"cs"`.

<sub>Checked in every state of the model (42 states)</sub>

- 🔎 `Peterson.cfg`: true in all 42 reachable states

#### 🔵 [`MutualExclusion`](#def-MutualExclusion) · always true — Checked in every state of this setup

Both processes are never in the critical section at the same time. *(author's description, unverified)*

**What the formula actually checks:** It is not true that ([`pc[0]`](#var-pc) equals `"cs"` and [`pc[1]`](#var-pc) equals `"cs"`).

<sub>Checked in every state of the model (42 states)</sub>

- 🔎 `Peterson.cfg`: true in all 42 reachable states

### <a id="not-guaranteed"></a>What is NOT guaranteed

- ⚠️ Nothing that is checked or proved looks at [`flag`](#var-flag): a wrong value there would go unnoticed.
- ⚠️ Nothing that is checked or proved looks at [`turn`](#var-turn): a wrong value there would go unnoticed.

## <a id="verdict"></a>Verdict

> [!WARNING]
> ⚠️ **No hard failures, but 2 warnings to review.**
>
> - ⚠️ [Nothing checks flag](#finding-unchecked-variable-flag)
> - ⚠️ [Nothing checks turn](#finding-unchecked-variable-turn)
>
> 🔎 The model checker explored all 42 distinct states within the sizes of this setup and found no broken rule.

## <a id="trust"></a>Can you trust this result?

Seven questions to ask before believing "all invariants hold" — answered from the evidence, not from anyone's say-so.

| # | Question |  | Answer |
|---:|:---|:---:|:---|
| 1 | <a id="trust-claim"></a>What exactly was checked, and by which tool? | ℹ️ | The model checker (TLC) explored 42 states of this one configuration: its guarantees hold only for these constant values, not for bigger systems. Nothing was proved: there is no TLAPS proof for this spec.<br>See: [Exhaustively explored 42 states - the guarantees only hold for this configuration](#finding-state-space); [All 1 checked invariant held in all 42 reachable states](#finding-tlc-ok); [The things in the system](#things) |
| 2 | <a id="trust-finished"></a>Did the check actually finish? | ✅ | Yes: TLC printed "No error has been found" with 0 states left to explore (42 states).<br>See: [All 1 checked invariant held in all 42 reachable states](#finding-tlc-ok) |
| 3 | <a id="trust-vacuity"></a>Does every part of the model actually get exercised? | ✅ | Every action happens (6 actions) and every checked invariant condition occurs.<br>See: [Would the checks notice a bug?](#mutations) |
| 4 | <a id="trust-meaning"></a>Do the rules say what the design means? | ⚠️ | Some rules may not say what the design needs: planted bugs that go unnoticed, unchecked state, or predicates that look like rules but are not checked. Only you can judge whether each rule matches the English requirement - read the invariants in plain words.<br>See: [Nothing checks flag](#finding-unchecked-variable-flag); [Nothing checks turn](#finding-unchecked-variable-turn); [13 of 13 planted bugs were caught by the model's checks](#finding-mutation-summary); [What must always be true](#always) |
| 5 | <a id="trust-proof"></a>Is the proof real? | ℹ️ | There is no proof; only model checking was done. |
| 6 | <a id="trust-model_vs_code"></a>Does the model match the code? | ℹ️ | Every result here is about the design as modeled, not about your implementation code. |
| 7 | <a id="trust-fairness"></a>What does the model assume about progress (fairness)? | ℹ️ | The model assumes: For every `self` in {`0`, `1`}: weak fairness on [`proc`](#def-proc)(`self`): if it stays possible forever, it eventually happens. Progress properties are only as believable as these assumptions.<br>See: [What must eventually happen](#eventually) |

## <a id="design"></a>The design at a glance

Boxes are the kinds of participants (with the data each one keeps), cylinders are message channels, and arrows are the steps that move messages. Green data is checked by at least one rule; **amber data is not checked by any rule** (amber-bordered channels likewise). Dashed arrows to *lost* are messages the environment may drop.

```mermaid
flowchart LR
    subgraph actor_ProcSet["ProcSet (0, 1)"]
        direction TB
        st_flag["flag"]:::unchecked
        st_pc["pc"]:::checked
        steps_actor_ProcSet(["steps: a0, a1, a2, a3, cs, a4"]):::steps
    end
    subgraph grp_shared["Shared state"]
        direction TB
        st_turn["turn"]:::unchecked
    end
    actor_ProcSet -.->|"a2"| grp_shared
    classDef checked fill:#dcfce7,stroke:#15803d,color:#14532d
    classDef unchecked fill:#fef3c7,stroke:#b45309,color:#78350f
    classDef mixed fill:#f7fee7,stroke:#b45309,stroke-dasharray:4 3,color:#365314
    classDef channel fill:#e0f2fe,stroke:#0369a1,color:#0c4a6e
    classDef channelUnchecked fill:#e0f2fe,stroke:#d97706,stroke-width:3px,color:#0c4a6e
    classDef steps fill:#ffffff,stroke:#9ca3af,stroke-dasharray:3 3,color:#374151
    classDef env fill:#f3f4f6,stroke:#6b7280,color:#374151
    classDef lost fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d
    classDef hl stroke:#7c3aed,stroke-width:4px
```

- **ProcSet** (0, 1) each keep [`flag`](#var-flag), [`pc`](#var-pc); their steps: [`a0`](#def-a0), [`a1`](#def-a1), [`a2`](#def-a2), [`a3`](#def-a3), [`cs`](#def-cs), [`a4`](#def-a4).
- Shared (global) state: [`turn`](#var-turn).
- ⚠️ No rule checks: [`flag`](#var-flag), [`turn`](#var-turn) (amber in the picture).

*What the picture could not determine:* The type of turn is not given by a type invariant.

### <a id="typical-run"></a>A typical run

A real behavior found by the model checker in which every step occurs at least once (one of the shortest). Read it top to bottom.

```mermaid
sequenceDiagram
    participant p_0 as 0 (ProcSet)
    Note over p_0: 2. a0<br/>pc[0]#58; #quot;a0#quot; → #quot;a1#quot;
    Note over p_0: 3. a1<br/>flag[0]#58; false → true<br/>pc[0]#58; #quot;a1#quot; → #quot;a2#quot;
    Note over p_0: 4. a2<br/>pc[0]#58; #quot;a2#quot; → #quot;a3#quot;<br/>turn#58; 0 → 1
    Note over p_0: 5. a3<br/>pc[0]#58; #quot;a3#quot; → #quot;cs#quot;
    Note over p_0: 6. cs<br/>pc[0]#58; #quot;cs#quot; → #quot;a4#quot;
    Note over p_0: 7. a4<br/>flag[0]#58; true → false<br/>pc[0]#58; #quot;a4#quot; → #quot;a0#quot;
```

<details><summary>The same run in words</summary>

1. Start: [`flag`](#var-flag) is `{ 0 → false, 1 → false }`, [`pc`](#var-pc) is `{ 0 → "a0", 1 → "a0" }`, [`turn`](#var-turn) is `0`.
2. [`a0`](#def-a0) (if [`pc[self]`](#var-pc) equals `"a0"`: [`pc[self]`](#var-pc) becomes `"a1"`) happens: [`pc`](#var-pc)`[0]` becomes `"a1"`.
3. [`a1`](#def-a1) (if [`pc[self]`](#var-pc) equals `"a1"`: [`flag[self]`](#var-flag) becomes true; [`pc[self]`](#var-pc) becomes `"a2"`) happens: [`flag`](#var-flag)`[0]` becomes `true`, [`pc`](#var-pc)`[0]` becomes `"a2"`.
4. [`a2`](#def-a2) (if [`pc[self]`](#var-pc) equals `"a2"`: [`turn`](#var-turn) becomes [`Other`](#def-Other)(`self`); [`pc[self]`](#var-pc) becomes `"a3"`) happens: [`pc`](#var-pc)`[0]` becomes `"a3"`, [`turn`](#var-turn) becomes `1`.
5. [`a3`](#def-a3) ([`pc[self]`](#var-pc) becomes `"cs"`) happens: [`pc`](#var-pc)`[0]` becomes `"cs"`.
6. [`cs`](#def-cs) ([`pc[self]`](#var-pc) becomes `"a4"`) happens: [`pc`](#var-pc)`[0]` becomes `"a4"`.
7. [`a4`](#def-a4) (if [`pc[self]`](#var-pc) equals `"a4"`: [`flag[self]`](#var-flag) becomes false; [`pc[self]`](#var-pc) becomes `"a0"`) happens: [`flag`](#var-flag)`[0]` becomes `false`, [`pc`](#var-pc)`[0]` becomes `"a0"`.

</details>

### <a id="lifecycles"></a>How key values change over time

Every value each expression takes in any reachable state, and which steps move it from one value to another (exact: computed from all reachable states).

**`flag[0]`**

```mermaid
stateDiagram-v2
    state "false" as v_FALSE
    state "true" as v_TRUE
    [*] --> v_FALSE
    v_FALSE --> v_TRUE : a1
    v_TRUE --> v_FALSE : a4
```

**`pc[0]`**

```mermaid
stateDiagram-v2
    state "#quot;a0#quot;" as v__a0_
    state "#quot;a1#quot;" as v__a1_
    state "#quot;a2#quot;" as v__a2_
    state "#quot;a3#quot;" as v__a3_
    state "#quot;cs#quot;" as v__cs_
    state "#quot;a4#quot;" as v__a4_
    [*] --> v__a0_
    v__a0_ --> v__a1_ : a0
    v__a1_ --> v__a2_ : a1
    v__a2_ --> v__a3_ : a2
    v__a3_ --> v__cs_ : a3
    v__cs_ --> v__a4_ : cs
    v__a4_ --> v__a0_ : a4
```

**`turn`**

```mermaid
stateDiagram-v2
    state "0" as v_0
    state "1" as v_1
    [*] --> v_0
    v_0 --> v_1 : a2
    v_1 --> v_0 : a2
```

## <a id="describes"></a>What this model describes

### <a id="things"></a>The things in the system

The model has no size parameters to configure: everything it describes is fixed in the specification itself.

### <a id="state"></a>What the system keeps track of

The model's state consists of 3 variables. Every step of the system changes some of them.

*How values are shown:* `[a, b]` is a list · `{a, b}` is a set (no order, no duplicates) · `{ k → v }` is a map (dictionary) · `{ field: value }` is a record (struct/object) · a bare name like `c1` is a named value from the model setup (like an enum constant).

#### <a id="var-flag"></a>`flag`

- **Starts as:** false for every `i` in {`0`, `1`}
- **Changed by:** [`a1`](#def-a1), [`a4`](#def-a4)
- **Checked by:** ⚠️ *no rule (other than its data shape) checks this value*

#### <a id="var-turn"></a>`turn`

- **Starts as:** `0`
- **Changed by:** [`a2`](#def-a2)
- **Checked by:** ⚠️ *no rule (other than its data shape) checks this value*

#### <a id="var-pc"></a>`pc`

- **Starts as:** `"a0"` for every `self` in [`ProcSet`](#def-ProcSet)
- **Changed by:** [`a0`](#def-a0), [`a1`](#def-a1), [`a2`](#def-a2), [`a3`](#def-a3), [`a4`](#def-a4), [`cs`](#def-cs)
- **Checked by:** [`MutualExclusion`](#def-MutualExclusion)

### <a id="interactions"></a>How the pieces interact

Rounded boxes are the things that can happen (actions); cylinders are the data the system keeps. A solid arrow means the action can **change** that data; a thin grey line means it only **reads** it. An action with no arrow to some data leaves it alone.

```mermaid
flowchart LR
    act_a0(["a0(self)"]):::action
    act_a1(["a1(self)"]):::action
    act_a2(["a2(self)"]):::action
    act_a3(["a3(self)"]):::action
    act_cs(["cs(self)"]):::action
    act_a4(["a4(self)"]):::action
    var_flag[("flag")]:::variable
    var_turn[("turn")]:::variable
    var_pc[("pc")]:::variable
    act_a0 --> var_pc
    act_a1 --> var_flag
    act_a1 --> var_pc
    act_a2 --> var_pc
    act_a2 --> var_turn
    act_a3 --> var_pc
    act_cs --> var_pc
    act_a4 --> var_flag
    act_a4 --> var_pc
    act_a3 -.- var_flag
    act_a3 -.- var_turn
    linkStyle 9,10 stroke:#9ca3af,stroke-width:1px
    classDef action fill:#fef3c7,stroke:#b45309,color:#78350f
    classDef uncertain fill:#fee2e2,stroke:#b91c1c,stroke-dasharray:4 3,color:#7f1d1d
    classDef variable fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a
```

### Stages of `pc`

`pc` records which stage the system is in (separately for each process). Arrows show which action moves it from one stage to the next.

```mermaid
stateDiagram-v2
    state "a0" as st_a0
    state "a1" as st_a1
    state "a2" as st_a2
    state "a3" as st_a3
    state "a4" as st_a4
    state "cs" as st_cs
    [*] --> st_a0
    st_a0 --> st_a1 : a0
    st_a1 --> st_a2 : a1
    st_a2 --> st_a3 : a2
    st_a3 --> st_cs : a3
    st_a4 --> st_a0 : a4
    st_cs --> st_a4 : cs
```

## <a id="always"></a>What must always be true

These are the safety rules (*invariants*): conditions that must hold in **every** state the system can reach. The model checker tries every possible order of events within the sizes of this setup and checks each rule in each state.

### <a id="def-MutualExclusion"></a>🛡️ `MutualExclusion` · always true — ✅ Checked

Both processes are never in the critical section at the same time. *(author's description, unverified)*

**What the formula actually checks:** It is not true that ([`pc[0]`](#var-pc) equals `"cs"` and [`pc[1]`](#var-pc) equals `"cs"`).

✅ **Held in all 42 reachable states**

**In plain English:**

- It is not true that ([`pc[0]`](#var-pc) equals `"cs"` and [`pc[1]`](#var-pc) equals `"cs"`)

**Data it looks at:** [`pc`](#var-pc)

**Actions that could break it** (they change that data): [`a0`](#def-a0), [`a1`](#def-a1), [`a2`](#def-a2), [`a3`](#def-a3), [`cs`](#def-cs), [`a4`](#def-a4)

<details><summary>Show TLA+</summary>

```tla
MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")
```

</details>

## <a id="mutations"></a>Would the checks notice a bug?

To test the tests, the tool planted small bugs in copies of the model and re-ran the checks. A good set of rules catches every planted bug; an unnoticed one means the rules miss that kind of mistake.

| Planted change | In action | Result |
|---|---|---|
| Remove the condition `pc[self] = "a0"` from [`a0`](#def-a0) (if [`pc[self]`](#var-pc) equals `"a0"`: [`pc[self]`](#var-pc) becomes `"a1"`)<br>Removed: `pc[self] = "a0"` | [`a0`](#def-a0) | ✅ caught by [`Liveness`](#def-Liveness) |
| Remove the condition `pc[self] = "a1"` from [`a1`](#def-a1) (if [`pc[self]`](#var-pc) equals `"a1"`: [`flag[self]`](#var-flag) becomes true; [`pc[self]`](#var-pc) becomes `"a2"`)<br>Removed: `pc[self] = "a1"` | [`a1`](#def-a1) | ✅ caught by [`Liveness`](#def-Liveness) |
| Remove the condition `pc[self] = "a2"` from [`a2`](#def-a2) (if [`pc[self]`](#var-pc) equals `"a2"`: [`turn`](#var-turn) becomes [`Other`](#def-Other)(`self`); [`pc[self]`](#var-pc) becomes `"a3"`)<br>Removed: `pc[self] = "a2"` | [`a2`](#def-a2) | ✅ caught by [`MutualExclusion`](#def-MutualExclusion) |
| Remove the condition `pc[self] = "a3"` from [`a3`](#def-a3) ([`pc[self]`](#var-pc) becomes `"cs"`)<br>Removed: `pc[self] = "a3"` | [`a3`](#def-a3) | ✅ caught by [`MutualExclusion`](#def-MutualExclusion) |
| Remove the condition `flag[Other(self)] = FALSE \/ turn = self` from [`a3`](#def-a3)<br>Removed: `flag[Other(self)] = FALSE \/ turn = self` | [`a3`](#def-a3) | ✅ caught by [`MutualExclusion`](#def-MutualExclusion) |
| Remove the condition `pc[self] = "a4"` from [`a4`](#def-a4) (if [`pc[self]`](#var-pc) equals `"a4"`: [`flag[self]`](#var-flag) becomes false; [`pc[self]`](#var-pc) becomes `"a0"`)<br>Removed: `pc[self] = "a4"` | [`a4`](#def-a4) | ✅ caught by [`Liveness`](#def-Liveness) |
| Remove the condition `pc[self] = "cs"` from [`cs`](#def-cs) ([`pc[self]`](#var-pc) becomes `"a4"`)<br>Removed: `pc[self] = "cs"` | [`cs`](#def-cs) | ✅ caught by [`Liveness`](#def-Liveness) |
| Delete [`a0`](#def-a0) from the model<br>Removed: `a0(self)` | [`a0`](#def-a0) | ✅ caught by the stuck-state (deadlock) check |
| Delete [`a1`](#def-a1) from the model<br>Removed: `a1(self)` | [`a1`](#def-a1) | ✅ caught by the stuck-state (deadlock) check |
| Delete [`a2`](#def-a2) from the model<br>Removed: `a2(self)` | [`a2`](#def-a2) | ✅ caught by the stuck-state (deadlock) check |
| Delete [`a3`](#def-a3) from the model<br>Removed: `a3(self)` | [`a3`](#def-a3) | ✅ caught by the stuck-state (deadlock) check |
| Delete [`a4`](#def-a4) from the model<br>Removed: `a4(self)` | [`a4`](#def-a4) | ✅ caught by the stuck-state (deadlock) check |
| Delete [`cs`](#def-cs) from the model<br>Removed: `cs(self)` | [`cs`](#def-cs) | ✅ caught by the stuck-state (deadlock) check |

## <a id="happen"></a>What can happen

The system moves in steps. In each step exactly **one** of these 6 actions happens; *When* lists what must be true for it to be possible, *Then* what it changes.

### <a id="def-a0"></a>⚡ `a0(self)` · step

**What the formula actually does:** if [`pc[self]`](#var-pc) equals `"a0"`: [`pc[self]`](#var-pc) becomes `"a1"`

🔁 Happens — taken 18 times while exploring every reachable state

For some `self` in {`0`, `1`}:

**When:**

- [`pc[self]`](#var-pc) equals `"a0"`

**Then:**

- [`pc[self]`](#var-pc) becomes `"a1"`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
a0(self) == /\ pc[self] = "a0"
            /\ pc' = [pc EXCEPT ![self] = "a1"]
            /\ UNCHANGED << flag, turn >>
```

</details>

### <a id="def-a1"></a>⚡ `a1(self)` · step

**What the formula actually does:** if [`pc[self]`](#var-pc) equals `"a1"`: [`flag[self]`](#var-flag) becomes true; [`pc[self]`](#var-pc) becomes `"a2"`

🔁 Happens — taken 18 times while exploring every reachable state

For some `self` in {`0`, `1`}:

**When:**

- [`pc[self]`](#var-pc) equals `"a1"`

**Then:**

- [`flag[self]`](#var-flag) becomes true
- [`pc[self]`](#var-pc) becomes `"a2"`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
a1(self) == /\ pc[self] = "a1"
            /\ flag' = [flag EXCEPT ![self] = TRUE]
            /\ pc' = [pc EXCEPT ![self] = "a2"]
            /\ turn' = turn
```

</details>

### <a id="def-a2"></a>⚡ `a2(self)` · step

**What the formula actually does:** if [`pc[self]`](#var-pc) equals `"a2"`: [`turn`](#var-turn) becomes [`Other`](#def-Other)(`self`); [`pc[self]`](#var-pc) becomes `"a3"`

🔁 Happens — taken 18 times while exploring every reachable state

For some `self` in {`0`, `1`}:

**When:**

- [`pc[self]`](#var-pc) equals `"a2"`

**Then:**

- [`turn`](#var-turn) becomes [`Other`](#def-Other)(`self`)
- [`pc[self]`](#var-pc) becomes `"a3"`

Nothing else changes.

**Terms used:** [`Other`](#def-Other)

<details><summary>Show TLA+</summary>

```tla
a2(self) == /\ pc[self] = "a2"
            /\ turn' = Other(self)
            /\ pc' = [pc EXCEPT ![self] = "a3"]
            /\ flag' = flag
```

</details>

### <a id="def-a3"></a>⚡ `a3(self)` · step

**What the formula actually does:** [`pc[self]`](#var-pc) becomes `"cs"`

🔁 Happens — taken 6 times while exploring every reachable state

For some `self` in {`0`, `1`}:

**When:**

- [`pc[self]`](#var-pc) equals `"a3"`
- At least one of [`flag`](#var-flag)\[[`Other`](#def-Other)(`self`)\] is false or [`turn`](#var-turn) equals `self` holds

**Then:**

- [`pc[self]`](#var-pc) becomes `"cs"`

Nothing else changes.

**Terms used:** [`Other`](#def-Other)

<details><summary>Show TLA+</summary>

```tla
a3(self) == /\ pc[self] = "a3"
            /\ flag[Other(self)] = FALSE \/ turn = self
            /\ pc' = [pc EXCEPT ![self] = "cs"]
            /\ UNCHANGED << flag, turn >>
```

</details>

### <a id="def-cs"></a>⚡ `cs(self)` · step

**What the formula actually does:** [`pc[self]`](#var-pc) becomes `"a4"`

🔁 Happens — taken 8 times while exploring every reachable state

For some `self` in {`0`, `1`}:

**When:**

- [`pc[self]`](#var-pc) equals `"cs"`
- True

**Then:**

- [`pc[self]`](#var-pc) becomes `"a4"`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
cs(self) == /\ pc[self] = "cs"
            /\ TRUE
            /\ pc' = [pc EXCEPT ![self] = "a4"]
            /\ UNCHANGED << flag, turn >>
```

</details>

### <a id="def-a4"></a>⚡ `a4(self)` · step

**What the formula actually does:** if [`pc[self]`](#var-pc) equals `"a4"`: [`flag[self]`](#var-flag) becomes false; [`pc[self]`](#var-pc) becomes `"a0"`

🔁 Happens — taken 8 times while exploring every reachable state

For some `self` in {`0`, `1`}:

**When:**

- [`pc[self]`](#var-pc) equals `"a4"`

**Then:**

- [`flag[self]`](#var-flag) becomes false
- [`pc[self]`](#var-pc) becomes `"a0"`

Nothing else changes.

<details><summary>Show TLA+</summary>

```tla
a4(self) == /\ pc[self] = "a4"
            /\ flag' = [flag EXCEPT ![self] = FALSE]
            /\ pc' = [pc EXCEPT ![self] = "a0"]
            /\ turn' = turn
```

</details>

## <a id="eventually"></a>What must eventually happen

These are *liveness* promises: things that must happen eventually, not in every single state.

### <a id="def-Liveness"></a>⏳ `Liveness` · over time — ✅ Checked

Every process that wants to enter eventually does. *(author's description, unverified)*

**What the formula actually checks:** For every `p` in {`0`, `1`}, whenever [`pc[p]`](#var-pc) equals `"a1"`, eventually [`pc[p]`](#var-pc) equals `"cs"`.

✅ **Holds** for every possible behavior within the sizes of this setup

**In plain English:**

- For every `p` in {`0`, `1`}, whenever [`pc[p]`](#var-pc) equals `"a1"`, eventually [`pc[p]`](#var-pc) equals `"cs"`

<details><summary>Show TLA+</summary>

```tla
Liveness == \A p \in {0, 1} : (pc[p] = "a1") ~> (pc[p] = "cs")
```

</details>

**Fairness assumptions** — the model assumes these steps are not postponed forever (progress promises rely on them; check they are realistic for your system):

- For every `self` in {`0`, `1`}: weak fairness on [`proc`](#def-proc)(`self`): if it stays possible forever, it eventually happens.

🧱 The model checker also verifies that the system never gets completely stuck (a state where no action is possible).

## <a id="limits"></a>What this check does not cover

- **Only the sizes written into the specification are explored** (for example the number of processes). A bug that needs a bigger system will not be found.
- **Data no rule checks:** [`flag`](#var-flag), [`turn`](#var-turn). Wrong values here would go unnoticed.
- **The model is not the code.** Even a fully checked model only shows the *design* is consistent; whether your implementation follows it is a separate question.

## <a id="findings"></a>All findings

### <a id="finding-unchecked-variable-flag"></a>⚠️ Nothing checks flag

No checked invariant or property (other than the type check) looks at [`flag`](#var-flag). If it held a wrong value, no check would notice.

About: [`flag`](#var-flag)

### <a id="finding-unchecked-variable-turn"></a>⚠️ Nothing checks turn

No checked invariant or property (other than the type check) looks at [`turn`](#var-turn). If it held a wrong value, no check would notice.

About: [`turn`](#var-turn)

### <a id="finding-state-space"></a>ℹ️ Exhaustively explored 42 states - the guarantees only hold for this configuration

Larger configurations (more processes, values, steps) were not checked.

### <a id="finding-checked-summary"></a>✅ What this configuration checks

Starting from the behavior [`Spec`](#def-Spec), the model checker verifies 1 invariant ([`MutualExclusion`](#def-MutualExclusion)) and 1 property ([`Liveness`](#def-Liveness)).

About: [`MutualExclusion`](#def-MutualExclusion), [`Liveness`](#def-Liveness)

### <a id="finding-mutation-summary"></a>✅ 13 of 13 planted bugs were caught by the model's checks

Each planted bug removes one condition from an action or one action from the model.

### <a id="finding-tlc-ok"></a>✅ All 1 checked invariant held in all 42 reachable states

The model checker explored every reachable state (longest behavior: 11 steps).

## <a id="terms"></a>Terms used in this model

Helper definitions that the rules and actions above refer to.

### <a id="def-proc"></a>What `proc(self)` means

- At least one of [`a0`](#def-a0)(`self`), [`a1`](#def-a1)(`self`), [`a2`](#def-a2)(`self`), [`a3`](#def-a3)(`self`), [`cs`](#def-cs)(`self`), or [`a4`](#def-a4)(`self`) holds

**Terms used:** [`a0`](#def-a0), [`a1`](#def-a1), [`a2`](#def-a2), [`a3`](#def-a3), [`a4`](#def-a4), [`cs`](#def-cs)

<details><summary>Show TLA+</summary>

```tla
proc(self) == a0(self) \/ a1(self) \/ a2(self) \/ a3(self) \/ cs(self)
                 \/ a4(self)
```

</details>

### <a id="def-Other"></a>What `Other(p)` means

- If `p` equals `0` then `1`, otherwise `0`

<details><summary>Show TLA+</summary>

```tla
Other(p) == IF p = 0 THEN 1 ELSE 0
```

</details>

### <a id="def-ProcSet"></a>What `ProcSet` means

- {`0`, `1`}

<details><summary>Show TLA+</summary>

```tla
ProcSet == ({0, 1})
```

</details>

### <a id="def-Spec"></a>What `Spec` means

- All of the following hold:
  - [`Init`](#def-Init)
  - Every step is either [`Next`](#def-Next) or leaves `vars` unchanged
  - For every `self` in {`0`, `1`}, if [`proc`](#def-proc)(`self`) stays possible, it eventually happens

**Terms used:** [`Init`](#def-Init), [`Next`](#def-Next), [`proc`](#def-proc)

<details><summary>Show TLA+</summary>

```tla
Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in {0, 1} : WF_vars(proc(self))
```

</details>

### <a id="def-Init"></a>What `Init` means

- All of the following hold:
  - [`flag`](#var-flag) equals a map that gives each `i` in {`0`, `1`} the value false
  - [`turn`](#var-turn) equals `0`
  - [`pc`](#var-pc) equals a map that gives each `self` in [`ProcSet`](#def-ProcSet) the value `"a0"`

**Terms used:** [`ProcSet`](#def-ProcSet)

<details><summary>Show TLA+</summary>

```tla
Init == (* Global variables *)
        /\ flag = [i \in {0, 1} |-> FALSE]
        /\ turn = 0
        /\ pc = [self \in ProcSet |-> "a0"]
```

</details>

### <a id="def-Next"></a>What `Next` means

- There is some `self` in {`0`, `1`} such that [`proc`](#def-proc)(`self`) holds

**Terms used:** [`proc`](#def-proc)

<details><summary>Show TLA+</summary>

```tla
Next == (\E self \in {0, 1}: proc(self))
```

</details>

## <a id="appendix"></a>Appendix

The complete technical reference (every definition with its TLA+, diagrams of the next-state relation and call graph) is in [Peterson.md](Peterson.md).
