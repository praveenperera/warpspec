---- MODULE NextIn ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x = 1
Next == x < 3 /\ x' \in Wide
Inv == x < 10001
====
