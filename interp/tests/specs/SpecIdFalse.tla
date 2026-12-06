---- MODULE SpecIdFalse ----
\* TLC applies Id to FALSE and stops on it (exit 151)
EXTENDS Naturals
VARIABLE x
Id(b) == b
Spec == (x = 0) /\ [][x' = x]_x /\ Id(FALSE)
====
