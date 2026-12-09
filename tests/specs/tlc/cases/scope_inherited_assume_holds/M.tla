---- MODULE M ----
EXTENDS Helper
VARIABLE x
Init == x = 0
Next == UNCHANGED x
R == TRUE
Inv == x = 0
====
