---- MODULE IvNeg ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality(5..1) + x >= 0
Val == PrintT(Cardinality(5..1))
ASSUME Val
====
