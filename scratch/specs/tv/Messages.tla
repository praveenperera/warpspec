---- MODULE Messages ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = {}
Next == Cardinality(x) < 2 /\ \E r \in Big : r.a > 98 /\ r.b > 98 /\ x' = x \cup {r}
Inv == x \subseteq Big
Rest == Cardinality(Big \ x) = 10000 - Cardinality(x)
====
