---- MODULE LateFrontierInvariant ----
\* Init's state has five successors and only the fourth breaks Inv. A frontier of two states
\* fills on the third, and TLC, with no such frontier, reports Inv at depth 1; so must a search
\* whose frontier filled, on the successors past it
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in 1..5
Inv == x # 4
====
