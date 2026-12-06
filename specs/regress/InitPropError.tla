---- MODULE InitPropError ----
\* P's initial predicate divides by zero on x = 1, Init's second state. TLC (2026.12.01,
\* -workers 1) stops inside Init with exit 75: 2 generated, 2 distinct, 2 left on queue,
\* depth 1; with Keep as the CONSTRAINT, which prunes x = 1, 2 generated, 1 distinct, 1 left
EXTENDS Integers
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
Keep == x # 1
P == (IF x = 1 THEN 1 \div (x - 1) = 1 ELSE TRUE) /\ []<>(x # 1)
====
