---- MODULE CardRec ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality([a : 1..3000, b : 1..3000]) > x
====
