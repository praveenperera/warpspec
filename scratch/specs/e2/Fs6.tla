---- MODULE Fs6 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
InvBig == \E f \in [1..6 -> 1..9] : f[6] = x + 1
====
