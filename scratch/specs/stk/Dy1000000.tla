---- MODULE Dy1000000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 1000000-3
Next == x < 1000000 /\ x' = x + 1
Inv == Cardinality((1..x) \ {3, x}) = x - 2
====
