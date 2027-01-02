---- MODULE Pow16 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == \A s \in SUBSET (1..16) : Cardinality(s) >= 0
====
