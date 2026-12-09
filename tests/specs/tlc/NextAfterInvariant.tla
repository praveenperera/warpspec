---- MODULE NextAfterInvariant ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \in {1, 2} /\ IF x' = 1 THEN TRUE ELSE Assert(FALSE, "late")
I == x # 1
Seen == x = 1
Late == x = 2
====
