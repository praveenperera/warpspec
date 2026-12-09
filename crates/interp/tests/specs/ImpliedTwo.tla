---- MODULE ImpliedTwo ----
EXTENDS Naturals
VARIABLE x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next == TRUE /\ (x < 1 => x' = x+1)
====
