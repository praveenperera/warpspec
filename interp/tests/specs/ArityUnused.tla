---- MODULE ArityUnused ----
EXTENDS Naturals
VARIABLE x
F(a) == a
G(a, b) == a = b
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
