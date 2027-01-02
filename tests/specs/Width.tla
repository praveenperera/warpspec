---- MODULE Width ----
\* a function over 1,030 keys
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..1030 |-> 0]
Next == x[1] < 2 /\ x' = [x EXCEPT ![1] = @ + 1]
====
