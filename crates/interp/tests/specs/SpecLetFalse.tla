---- MODULE SpecLetFalse ----
\* TLC sees through the LET and stops on FALSE (exit 151)
EXTENDS Naturals
VARIABLE x
Spec == (x = 0) /\ [][x' = x]_x /\ (LET F == FALSE IN F)
====
