---- MODULE InitWide ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x \in Wide
Next == x = 10000 /\ x' = 10001
Inv == x # 10001
====
