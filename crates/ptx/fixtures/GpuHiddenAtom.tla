---- MODULE GpuHiddenAtom ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == x = 1
Q == 1 \div x = 1
R == <>(1 \div (x * 2) = 1)
====
