---- MODULE ConstraintOrder ----
\* TLC prunes x = 1 by CONSTRAINT before ACTION_CONSTRAINT divides by
\* x' - 1, and still checks Inv on the pruned state
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Bound == x % 2 = 0
Allowed == 1 \div (x' - 1) >= 0
Inv == x = 0
====
