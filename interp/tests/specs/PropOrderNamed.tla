---- MODULE PropOrderNamed ----
VARIABLE x
Init == x = 0
Next == x' = x
A == x = 1
B == x = 2
P == []A /\ x = 0
Q == []B
====
