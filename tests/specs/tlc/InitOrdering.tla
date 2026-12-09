---- MODULE InitOrdering ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == x # 0
P == x = 0 \/ Assert(FALSE, "later initial state")
====
