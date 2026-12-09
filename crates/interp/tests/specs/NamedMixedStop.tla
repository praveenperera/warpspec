---- MODULE NamedMixedStop ----
EXTENDS Integers
VARIABLE x
S == {1, "a"}
Init == x = 0
Next == x' = x /\ "a" \in S
====
