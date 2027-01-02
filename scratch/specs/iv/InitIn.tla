---- MODULE InitIn ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x \in 0..9000
Next == x = 9000 /\ x' = 9001
Inv == x # 9001
====
