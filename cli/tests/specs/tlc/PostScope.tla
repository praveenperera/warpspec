---- MODULE PostScope ----
EXTENDS TLC
CONSTANT P
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Replacement == FALSE
====
