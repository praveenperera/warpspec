---- MODULE SeqI2000 ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == Len([i \in 1..2000 |-> i + x]) = 2000
====
