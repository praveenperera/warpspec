---- MODULE KeptPropError ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
P == (1 \div (x - 1) # 0) /\ []<>(x # 1)
====
