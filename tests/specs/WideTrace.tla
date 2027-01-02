---- MODULE WideTrace ----
\* two counters at either end of a 140-entry function, whose sum the invariant bounds
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..140 |-> 0]
Next == \/ x[1] < 2 /\ x' = [x EXCEPT ![1] = @ + 1]
        \/ x[140] < 2 /\ x' = [x EXCEPT ![140] = @ + 1]
Inv == x[1] + x[140] < 3
====
