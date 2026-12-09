---- MODULE PropOrder ----
VARIABLE x
Init == x = 0
Next == x' = x
P == [](x = 1) /\ x = 0
Q == [](x = 2)
====
