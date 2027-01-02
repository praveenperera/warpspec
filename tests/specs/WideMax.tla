---- MODULE WideMax ----
\* two counters at either end of a 1024-entry function, whose sum the invariant bounds, so the
\* last entry changes and decides the violation
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..1024 |-> 0]
Next == \/ x[1] < 2 /\ x' = [x EXCEPT ![1] = @ + 1]
        \/ x[1024] < 2 /\ x' = [x EXCEPT ![1024] = @ + 1]
Inv == x[1] + x[1024] < 3
====
