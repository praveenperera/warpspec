---- MODULE M ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
R(a,b) == FALSE
Inv == TRUE
====
