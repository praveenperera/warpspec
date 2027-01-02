---- MODULE ExI ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == \E y \in Wide : y = 9000 + x
====
