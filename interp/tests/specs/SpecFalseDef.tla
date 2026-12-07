---- MODULE SpecFalseDef ----
EXTENDS Naturals
VARIABLE x
CF == FALSE
Init == x = 0
Next == x' = x
Spec == CF /\ Init /\ [][Next]_x
====
