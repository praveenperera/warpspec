---- MODULE NextRt ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x = 9000
Next == x < 9003 /\ \E y \in 1..x : y > 8998 /\ x' = y + 1
Inv == x < 10001
====
