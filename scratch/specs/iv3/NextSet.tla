---- MODULE NextSet ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
Init == x = {}
Next == Cardinality(x) < 2 /\ \E y \in Wide : y > 9996 /\ x' = x \cup {y}
Inv == x \subseteq Wide
====
