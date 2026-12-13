---- MODULE UnseenAtomError ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == []<>(1 \div x = 0)
Q == (x = 0) /\ []<>(x = 0)
====
