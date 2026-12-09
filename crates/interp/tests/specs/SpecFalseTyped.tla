---- MODULE SpecFalseTyped ----
EXTENDS Naturals
VARIABLE x
CF == 1 = 2
TypeOK == x \in 0..2
Spec == CF /\ x = 0 /\ [][x' = (x + 1) % 3]_x
====
