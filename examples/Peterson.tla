------------------------------ MODULE Peterson ------------------------------
(***************************************************************************)
(* Peterson's mutual exclusion algorithm for two processes, in PlusCal.    *)
(***************************************************************************)
EXTENDS Integers, TLC

Other(p) == IF p = 0 THEN 1 ELSE 0

(* --algorithm Peterson
variables flag = [i \in {0, 1} |-> FALSE], turn = 0;

fair process proc \in {0, 1}
begin
a0: while TRUE do
a1:   flag[self] := TRUE;
a2:   turn := Other(self);
a3:   await flag[Other(self)] = FALSE \/ turn = self;
cs:   skip;  \* critical section
a4:   flag[self] := FALSE;
    end while;
end process;
end algorithm; *)
\* BEGIN TRANSLATION
VARIABLES flag, turn, pc

vars == << flag, turn, pc >>

ProcSet == ({0, 1})

Init == (* Global variables *)
        /\ flag = [i \in {0, 1} |-> FALSE]
        /\ turn = 0
        /\ pc = [self \in ProcSet |-> "a0"]

a0(self) == /\ pc[self] = "a0"
            /\ pc' = [pc EXCEPT ![self] = "a1"]
            /\ UNCHANGED << flag, turn >>

a1(self) == /\ pc[self] = "a1"
            /\ flag' = [flag EXCEPT ![self] = TRUE]
            /\ pc' = [pc EXCEPT ![self] = "a2"]
            /\ turn' = turn

a2(self) == /\ pc[self] = "a2"
            /\ turn' = Other(self)
            /\ pc' = [pc EXCEPT ![self] = "a3"]
            /\ flag' = flag

a3(self) == /\ pc[self] = "a3"
            /\ flag[Other(self)] = FALSE \/ turn = self
            /\ pc' = [pc EXCEPT ![self] = "cs"]
            /\ UNCHANGED << flag, turn >>

cs(self) == /\ pc[self] = "cs"
            /\ TRUE
            /\ pc' = [pc EXCEPT ![self] = "a4"]
            /\ UNCHANGED << flag, turn >>

a4(self) == /\ pc[self] = "a4"
            /\ flag' = [flag EXCEPT ![self] = FALSE]
            /\ pc' = [pc EXCEPT ![self] = "a0"]
            /\ turn' = turn

proc(self) == a0(self) \/ a1(self) \/ a2(self) \/ a3(self) \/ cs(self)
                 \/ a4(self)

Next == (\E self \in {0, 1}: proc(self))

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in {0, 1} : WF_vars(proc(self))

\* END TRANSLATION

\* Both processes are never in the critical section at the same time.
MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")

\* Every process that wants to enter eventually does.
Liveness == \A p \in {0, 1} : (pc[p] = "a1") ~> (pc[p] = "cs")
=============================================================================
