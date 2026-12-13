---- MODULE PropOrder ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
A == x = 1
Bad == 1 \div x = 1
P == A /\ []<>(x = 0)
Q == Bad /\ []<>(x = 0)
====
