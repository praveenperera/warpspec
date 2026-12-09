---- MODULE M ----
EXTENDS Helper
VARIABLE x
Init == x = 0
Next == UNCHANGED x
R(a,b) == FALSE
Inv == x = 0 /\ B
====
