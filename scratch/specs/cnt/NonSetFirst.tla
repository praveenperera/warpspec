---- MODULE NonSetFirst ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality(3 \X (1..0)) + x >= 0
Val == PrintT(Cardinality(3 \X (1..0)))
ASSUME Val
====
