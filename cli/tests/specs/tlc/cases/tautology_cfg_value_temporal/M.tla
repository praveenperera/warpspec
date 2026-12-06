---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
A == <>(x = 1) \/ TRUE
P == A \/ <>(x = 1)
====
