---- MODULE PropCounts ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
P == (x # 1) /\ []<>(x = 2)
====
