---- MODULE NextEx ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x = 1
Next == x < 3 /\ \E y \in Wide : y > 9990 /\ x' = y
Inv == x < 10001
====
