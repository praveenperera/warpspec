---- MODULE IvCard300 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 297
Next == x < 300 /\ x' = x + 1
Inv == Cardinality((1..x) \ {3, x}) = x - 2
====
