---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
P == PrintT("RUN-ONCE") \/ <>(x = 3)
Q == <>(x \in {0, 1})
====
