---- MODULE M ----

VARIABLE x
Init == x = 0
Next == UNCHANGED x
I == FALSE
P == TRUE \/ <>(x = 1)
====
