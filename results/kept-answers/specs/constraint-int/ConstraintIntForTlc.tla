---- MODULE ConstraintIntForTlc ----
\* ConstraintIntSafe for TLC. Its constraints are true of both states, but the sum in them leaves
\* TLC's 32 bits at x = 1
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
C == x \in 0..1
A == x' \in 0..1
P == x' = 0
====
