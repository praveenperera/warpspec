---- MODULE SpecLetSplitTrue ----
\* the LET's TRUE part is dropped and its state part joins Init
EXTENDS Naturals
VARIABLE x
Id2(v) == v = 0
Spec == (x = 0) /\ (LET F == TRUE IN F /\ Id2(x)) /\ [][x' = x]_x
====
