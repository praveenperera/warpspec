---- MODULE ShadowTLCGet ----
\* A spec's own TLCGet is no Java operator, so the substitution is constant level
EXTENDS Naturals
CONSTANT C
VARIABLE x
TLCGet(k) == 1 % k
Replacement == TLCGet(0)
Init == x = 0
Next == UNCHANGED x
====
