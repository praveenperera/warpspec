---- MODULE SpecLetStr ----
\* a LET definition that is a string, reached through an operator's argument, is the value
\* TLC's startup gave the string (exit 151)
EXTENDS Naturals
VARIABLE x
Id(b) == b
Spec == x = 0 /\ [][x' = x]_x /\ LET S == "s" IN Id(S)
====
