---- MODULE DeadInitDup ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1} \/ x = 0
Next == x = 1 /\ x' = 1
====
