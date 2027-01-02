---- MODULE BigFnSet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
InvBig == \E f \in [1..8 -> 1..9] : f[8] = x + 1
====
