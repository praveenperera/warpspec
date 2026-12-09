---- MODULE RuntimeMixedStop ----
EXTENDS Integers
VARIABLE x
S == {0, 1, "a"}
Init == x = 0
Next == x' = (x + 1) % 3 /\ x \in S
====
