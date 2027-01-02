---- MODULE CardProdDyn ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality((x..3000) \X (1..3000)) > x
====
