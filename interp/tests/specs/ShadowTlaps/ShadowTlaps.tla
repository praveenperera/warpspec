---- MODULE ShadowTlaps ----
\* TLC loads the local TLAPS beside it and fails on its ASSUME
EXTENDS Naturals, TLAPS
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
