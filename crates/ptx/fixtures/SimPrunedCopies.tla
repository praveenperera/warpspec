---- MODULE SimPrunedCopies ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x = 0
        /\ \E i \in 1..8 : TRUE
        /\ x' = 1
C == x = 0
Inv == x = 0
====
