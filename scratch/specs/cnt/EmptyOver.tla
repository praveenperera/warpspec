---- MODULE EmptyOver ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality({} \X (1..100000) \X (1..100000)) + x >= 0
Val == PrintT(Cardinality({} \X (1..100000) \X (1..100000)))
ASSUME Val
====
