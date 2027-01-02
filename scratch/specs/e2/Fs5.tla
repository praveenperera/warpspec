---- MODULE Fs5 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
InvBig == \E f \in [1..5 -> 1..9] : f[5] = x + 1
====
