---- MODULE RecSmall ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality([a : 1..3, b : {1, 2}]) + x >= 0
Val == PrintT(Cardinality([a : 1..3, b : {1, 2}]))
ASSUME Val
====
