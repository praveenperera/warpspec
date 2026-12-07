---- MODULE BoxBox ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Prop == [][](x = 0)
====
