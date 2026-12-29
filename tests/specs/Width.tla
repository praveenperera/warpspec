---- MODULE Width ----
\* A state past 2048 words at --int-bits 32.
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..4102 |-> 0]
Next == x[1] < 2 /\ x' = [x EXCEPT ![1] = @ + 1]
====
