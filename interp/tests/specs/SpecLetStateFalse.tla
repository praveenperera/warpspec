---- MODULE SpecLetStateFalse ----
\* a LET of state level is an initial predicate whole, so FALSE there
\* leaves no initial state and TLC passes with none
EXTENDS Naturals
VARIABLE x
Spec == (LET F == FALSE /\ x = 0 IN F) /\ [][x' = x]_x
====
