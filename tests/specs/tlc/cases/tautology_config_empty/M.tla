---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
A == \A i \in {}: <>(x = i)
P == A /\ [](x = 0)
====
