---- MODULE P5 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 100 /\ x' = x \cup {k + Cardinality(x) : k \in 1..3}
Inv == \A i \in x : i < 200
====
