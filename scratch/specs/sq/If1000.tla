---- MODULE If1000 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
S(n) == [y \in 1..n |-> y + x]
T(n) == [y \in 1..n |-> <<y, x>>]
Inv == Len(IF x > 2 THEN S(1000) ELSE <<x>>) \in {1, 1000}
====
