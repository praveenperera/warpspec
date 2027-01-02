---- MODULE MixI ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality({1, TRUE} \X (1..3000000)) + x >= 0
====
