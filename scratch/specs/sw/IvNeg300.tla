---- MODULE IvNeg300 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 297
Next == x < 300 /\ x' = x + 1
Inv == Cardinality((0-x)..x) = 2*x+1 /\ (-5) \in (0-x)..x
====
