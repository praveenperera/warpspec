---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
A == <>(x = 0)
P == A \/ <>(x = 1)
====
