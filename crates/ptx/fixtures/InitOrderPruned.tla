---- MODULE InitOrderPruned ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
Keep == x # 0
A == x # 1
B == x # 0
====
