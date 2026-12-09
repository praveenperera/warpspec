---- MODULE Wrapper ----
\* Alias only calls A, so TLC's coverage lists A and the dead Dead, by where they are defined,
\* and not Alias
EXTENDS Naturals
VARIABLE x
Init == x = 0
Dead == FALSE /\ x' = x
A == x' = x
Alias == A
Next == Alias \/ Dead
====
