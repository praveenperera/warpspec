---- MODULE WideMax ----
\* A state past 2048 words at --int-bits 32.
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..4098 |-> 0]
Next == \/ x[1] < 2 /\ x' = [x EXCEPT ![1] = @ + 1]
        \/ x[4098] < 2 /\ x' = [x EXCEPT ![4098] = @ + 1]
Inv == x[1] + x[4098] < 3
====
