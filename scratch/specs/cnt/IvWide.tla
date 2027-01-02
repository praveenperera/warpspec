---- MODULE IvWide ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality((-2000000000)..2000000000) + x >= 0
Val == PrintT(Cardinality((-2000000000)..2000000000))
ASSUME Val
====
