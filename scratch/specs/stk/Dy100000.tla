---- MODULE Dy100000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 100000-3
Next == x < 100000 /\ x' = x + 1
Inv == Cardinality((1..x) \ {3, x}) = x - 2
====
