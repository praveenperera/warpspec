---- MODULE FunOver ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality([1..10 -> 1..10]) + x >= 0
Val == PrintT(Cardinality([1..10 -> 1..10]))
ASSUME Val
====
