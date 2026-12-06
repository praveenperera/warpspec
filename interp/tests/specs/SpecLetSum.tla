---- MODULE SpecLetSum ----
\* a LET definition that is no literal is read through to its body, an initial predicate
\* that is not a Boolean (exit 75)
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = x]_x /\ LET C == 1 + 3 IN C
====
