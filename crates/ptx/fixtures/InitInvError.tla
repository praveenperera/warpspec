---- MODULE InitInvError ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
A == 1 \div (x - 1) # 0
P == []<>(x # 1)
====
