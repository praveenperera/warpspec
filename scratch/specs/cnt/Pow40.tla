---- MODULE Pow40 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality(SUBSET (1..40)) + x >= 0
Val == PrintT(Cardinality(SUBSET (1..40)))
ASSUME Val
====
