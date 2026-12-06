---- MODULE ShadowTLCGetLet ----
\* A LET's own TLCGet is no Java operator, so the substitution is constant level
EXTENDS Naturals
CONSTANT C
VARIABLE x
Local == LET TLCGet(k) == 1 % k IN TLCGet(0)
Init == x = 0
Next == UNCHANGED x
====
