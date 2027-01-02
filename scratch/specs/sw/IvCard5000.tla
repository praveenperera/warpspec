---- MODULE IvCard5000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 4997
Next == x < 5000 /\ x' = x + 1
Inv == Cardinality((1..x) \ {3, x}) = x - 2
====
