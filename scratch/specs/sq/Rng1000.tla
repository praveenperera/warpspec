---- MODULE Rng1000 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
S(n) == [y \in 1..n |-> y + x]
T(n) == [y \in 1..n |-> <<y, x>>]
Inv == Cardinality({S(1000)[i] : i \in DOMAIN S(1000)}) = 1000
====
