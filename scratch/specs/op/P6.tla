---- MODULE P6 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 100 /\ x' = {i \in 1..(Cardinality(x) + 2) : i > 0}
Inv == \A i \in x : i < 200
====
