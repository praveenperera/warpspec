---- MODULE Fs7 ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
InvBig == \E f \in [1..7 -> 1..9] : f[7] = x + 1
====
