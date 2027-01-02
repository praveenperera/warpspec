---- MODULE RegisterValues ----
\* Each step prints what three registers hold: a sum Next keeps, the last function a step
\* stored, and how often the invariant ran
EXTENDS Naturals, TLC
VARIABLE x
Show(i) == PrintT(<<"register", i, TLCGet(i)>>)
Init == /\ x = 0
        /\ TLCSet(1, 10)
        /\ TLCSet(2, [k \in 1..2 |-> {k}])
        /\ TLCSet(3, 0)
Next == /\ x < 3
        /\ x' = x + 1
        /\ TLCSet(1, TLCGet(1) + x)
        /\ TLCSet(2, [k \in 1..2 |-> {k, x}])
        /\ Show(1)
        /\ Show(2)
        /\ Show(3)
Inv == TLCSet(3, TLCGet(3) + 1)
====
