---- MODULE LiveStepEvalArena ----
\* As LiveStepEval, in a model that holds q, a sequence of sequences, as interned handles: once
\* a step atom has every variable assigned, such a model folded a quantifier into one guard
\* with a branch count, which evaluated every member and raised each one's errors. TLC stops
\* at the first member that decides it, [id |-> 1, sv |-> 1]
EXTENDS Naturals, Sequences
VARIABLES msgs, x, q
vars == <<msgs, x, q>>
TypeOK == /\ msgs \subseteq [id : {1, 2}, sv : 0..3]
          /\ x \in 0..2
          /\ q \in Seq(Seq(Nat))
f == [i \in 0..2 |-> i]

Init == msgs = {[id |-> 1, sv |-> 1], [id |-> 2, sv |-> 3]} /\ x = 0 /\ q = <<<<1>>>>
Inc == x < 2 /\ x' = x + 1 /\ UNCHANGED <<msgs, q>>
\* drops [id |-> 1, sv |-> 1]
Drop == \E m \in msgs : m.id = 1 /\ msgs' = msgs \ {m} /\ UNCHANGED <<x, q>>

B(m) == x' = x + 1 /\ f[m.sv] >= 0 /\ UNCHANGED <<msgs, q>>
Take(m) == f[m.sv] >= 0 /\ msgs' = msgs \ {m}

FairSpec == Init /\ [][Inc]_vars /\ WF_vars(\E m \in msgs : B(m))
DropSpec == Init /\ [][Drop]_vars
IncSpec == Init /\ [][Inc]_vars

Reach == <>(x = 2)
\* [A]_v evaluates A first on every edge: on the stuttering step at x = 2 the first member's
\* x' = x + 1 is FALSE, and its f[m.sv + 2], f[3], is TLC's error
Settles == <>[][\E m \in msgs : x' = x + 1 \/ f[m.sv + 2] >= 0]_vars
Taken == [][\E m \in msgs : Take(m)]_vars
====
