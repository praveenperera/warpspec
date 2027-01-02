---- MODULE IvMaxI ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality(0..2147483647) + x >= 0
====
