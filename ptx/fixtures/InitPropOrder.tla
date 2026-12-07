---- MODULE InitPropOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
P == x # 0
Q == IF x = 0 THEN Assert(FALSE, "later property") ELSE TRUE
====
