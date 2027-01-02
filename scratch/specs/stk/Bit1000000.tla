---- MODULE Bit1000000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == Cardinality((1..1000000) \ {x}) = 999999 /\ x \in ((1..1000000) \cup {x+1}) /\ ((1..1000000) \ {x}) \cup {x} = 1..1000000
====
