---- MODULE PrintBeforeViolation ----
\* An invariant prints on one state and fails on the next
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
Inv == x < 3 /\ (x = 2 => PrintT("two"))
====
