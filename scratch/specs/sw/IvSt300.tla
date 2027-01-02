---- MODULE IvSt300 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 300 /\ x' = 1..(Cardinality(x) * 2 + 1)
Inv == x \subseteq 1..100000
====
