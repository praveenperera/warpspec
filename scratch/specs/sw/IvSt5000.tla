---- MODULE IvSt5000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 5000 /\ x' = 1..(Cardinality(x) * 2 + 1)
Inv == x \subseteq 1..100000
====
