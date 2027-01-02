---- MODULE Bit100000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == Cardinality((1..100000) \ {x}) = 99999 /\ x \in ((1..100000) \cup {x+1}) /\ ((1..100000) \ {x}) \cup {x} = 1..100000
====
