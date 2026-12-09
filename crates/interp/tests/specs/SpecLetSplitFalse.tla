---- MODULE SpecLetSplitFalse ----
\* TLC splits the LET's conjunction and stops on its FALSE part (exit 151)
EXTENDS Naturals
VARIABLE x
Id2(v) == v = 0
Spec == (x = 0) /\ (LET F == FALSE IN F /\ Id2(x)) /\ [][x' = x]_x
====
