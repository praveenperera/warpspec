---- MODULE AllPruned ----
\* the CONSTRAINT keeps none of Init's states, which TLC still counts as a level (issue #35)
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..3
Next == x' = x + 1
Bound == x > 5
Depth == PrintT(TLCGet("diameter")) /\ TLCGet("diameter") = 1
====
