---- MODULE Un ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality(((1..3) \cup (2..5)) \X (1..3000000)) + x >= 0
Val == PrintT(Cardinality(((1..3) \cup (2..5)) \X (1..3000000)))
ASSUME Val
====
