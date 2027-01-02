---- MODULE RecOver ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality([b : 1..100000, a : 1..100000]) + x >= 0
Val == PrintT(Cardinality([b : 1..100000, a : 1..100000]))
ASSUME Val
====
