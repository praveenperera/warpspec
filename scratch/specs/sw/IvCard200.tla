---- MODULE IvCard200 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 197
Next == x < 200 /\ x' = x + 1
Inv == Cardinality((1..x) \ {3, x}) = x - 2
====
