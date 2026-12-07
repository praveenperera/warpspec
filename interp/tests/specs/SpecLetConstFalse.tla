---- MODULE SpecLetConstFalse ----
\* TLC follows the LET to the constant C, which is FALSE (exit 151)
EXTENDS Naturals
VARIABLE x
C == FALSE
Spec == (x = 0) /\ [][x' = x]_x /\ (LET F == C IN F)
====
