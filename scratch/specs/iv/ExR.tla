---- MODULE ExR ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == \E e \in Big : e.a = 2 /\ e.b = 99 + (x \div x)
====
