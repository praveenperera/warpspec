---- MODULE NamedMixed ----
EXTENDS Integers
VARIABLE x
S == {1, "a"}
Init == x = 0
Next == x' = x /\ 1 \in S
====
