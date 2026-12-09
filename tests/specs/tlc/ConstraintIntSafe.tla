---- MODULE ConstraintIntSafe ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
C == x = 0 \/ 2147483647 + x > 0
A == x' = 0 \/ 2147483647 + x' > 0
P == x' = 0
====
