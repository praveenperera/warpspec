---- MODULE ArityConst ----
EXTENDS Naturals
CONSTANT C
VARIABLE x
G(a) == a
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
