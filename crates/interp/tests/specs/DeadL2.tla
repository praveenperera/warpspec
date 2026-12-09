---- MODULE DeadL2 ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == x < 3 /\ x' = x + 2
====
