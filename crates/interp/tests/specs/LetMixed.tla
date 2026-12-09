---- MODULE LetMixed ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x /\ LET S == {1, "a"} IN 1 \in S
====
