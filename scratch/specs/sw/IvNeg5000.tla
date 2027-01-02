---- MODULE IvNeg5000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 4997
Next == x < 5000 /\ x' = x + 1
Inv == Cardinality((0-x)..x) = 2*x+1 /\ (-5) \in (0-x)..x
====
