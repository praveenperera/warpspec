---- MODULE OverEmpty ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality((1..100000) \X (1..100000) \X {}) + x >= 0
Val == PrintT(Cardinality((1..100000) \X (1..100000) \X {}))
ASSUME Val
====
