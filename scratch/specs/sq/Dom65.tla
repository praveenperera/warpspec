---- MODULE Dom65 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
S(n) == [y \in 1..n |-> y + x]
T(n) == [y \in 1..n |-> <<y, x>>]
Inv == DOMAIN S(65) = 1..65
====
