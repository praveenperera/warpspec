---- MODULE NonSet ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality((1..5) \X 3) + x >= 0
Val == PrintT(Cardinality((1..5) \X 3))
ASSUME Val
====
