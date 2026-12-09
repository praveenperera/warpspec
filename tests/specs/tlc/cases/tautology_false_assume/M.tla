---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME FALSE
P == \A i \in {}: <>(x = i)
====
