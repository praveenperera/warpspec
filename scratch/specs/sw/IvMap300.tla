---- MODULE IvMap300 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 297
Next == x < 300 /\ x' = x + 1
Inv == Cardinality({i * 2 : i \in 1..x}) = x /\ {i \in 1..x : i > x - 2} = {x-1, x}
====
