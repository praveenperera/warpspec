---- MODULE PA ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 5000 /\ x' = 1..(Cardinality(x) * 2 + 1)
Inv == Cardinality(x) < 20000
====
