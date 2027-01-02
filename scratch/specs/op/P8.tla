---- MODULE P8 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 100 /\ x' = x \cup {[a |-> Cardinality(x)]}
Inv == \A i \in x : i.a < 200
====
