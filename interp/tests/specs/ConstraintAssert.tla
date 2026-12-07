---- MODULE ConstraintAssert ----
EXTENDS Naturals, TLC, Sequences
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ y' = y
Con == IF x = 0 THEN TRUE ELSE Assert(FALSE, "c")
====
