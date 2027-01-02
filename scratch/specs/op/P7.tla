---- MODULE P7 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 100 /\ x' = x \cup {<<Cardinality(x), 1>>}
Inv == \A i \in x : i[1] < 200
====
