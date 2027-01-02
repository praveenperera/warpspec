---- MODULE Vw ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Vv == <<x[1], x[90]>>
Init == x = [i \in 1..90 |-> i % 4]
Next == \E j \in {1, 2, 90} : x' = [x EXCEPT ![j] = (@ + 1) % 4]
Inv == x[3] = 3
====
