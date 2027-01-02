---- MODULE Climb ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [i \in 1..70 |-> 0]
Next == x[70] < 40 /\ x' = [x EXCEPT ![70] = @ + 1, ![1] = @ + 2]
Inv == x[1] = 2 * x[70]
====
