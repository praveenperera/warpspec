---- MODULE W9 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 300 /\ \E k \in 1..2 : x' = 1..(Cardinality(x) * 2 + k)
Inv == TRUE
Pr == <>[](Cardinality(x) > 100)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
====
