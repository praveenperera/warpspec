---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
P == (LET A == x = 0 IN TRUE) \/ <>(x = 2)
====
