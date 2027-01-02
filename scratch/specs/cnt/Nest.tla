---- MODULE Nest ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality(SUBSET ((1..5) \X (1..5))) + x >= 0
Val == PrintT(Cardinality(SUBSET ((1..5) \X (1..5))))
ASSUME Val
====
