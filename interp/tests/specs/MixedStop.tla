---- MODULE MixedStop ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x /\ 2 \in {1, "a"}
====
