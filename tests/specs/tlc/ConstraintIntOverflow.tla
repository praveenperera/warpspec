---- MODULE ConstraintIntOverflow ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (IF x = 0 THEN 1 ELSE (2147483647 * (x + 1)))
C == x = 0 \/ 2147483647 + x > 0
A == x' = 0 \/ 2147483647 + x' > 0
P == x' = 0
====
