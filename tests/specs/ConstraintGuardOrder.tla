---- MODULE ConstraintGuardOrder ----
\* TLC evaluates Bound's conjuncts in order: y % 2 = 0 prunes the successor, so
\* the division by x = 0 after it is never evaluated and no error is raised
EXTENDS Integers
VARIABLES x, y
Init == x = 1 /\ y = 0
Next == x' = 0 /\ y' = y + 5
Bound == y % 2 = 0 /\ 10 \div x > 0
Inv == x \in 0..1
====
