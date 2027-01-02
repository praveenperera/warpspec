---- MODULE Filt ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality({y \in 1..10 : y > 4} \X (1..3000000)) + x >= 0
Val == PrintT(Cardinality({y \in 1..10 : y > 4} \X (1..3000000)))
ASSUME Val
====
