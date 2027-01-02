---- MODULE NonInt ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality(1..TRUE) + x >= 0
Val == PrintT(Cardinality(1..TRUE))
ASSUME Val
====
