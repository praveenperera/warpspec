---- MODULE EmptyNonSet ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality({} \X 3) + x >= 0
Val == PrintT(Cardinality({} \X 3))
ASSUME Val
====
