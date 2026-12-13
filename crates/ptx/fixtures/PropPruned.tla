---- MODULE PropPruned ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
Keep == x # 0
P == (x # 0) /\ []<>(x = 2)
====
