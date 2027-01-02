---- MODULE ConstraintIntForTlc ----
\* ConstraintIntSafe for TLC. Its constraint is true of both states, but the sum in it leaves TLC's
\* 32 bits at x = 1
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
C == x \in 0..1
P == x' = 0
====
