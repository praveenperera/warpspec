---- MODULE IvNeg200 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 197
Next == x < 200 /\ x' = x + 1
Inv == Cardinality((0-x)..x) = 2*x+1 /\ (-5) \in (0-x)..x
====
