---- MODULE LiveInitOrder ----
\* TLC checks each initial state as Init finds it, the ones the CONSTRAINT prunes too: its
\* invariants, then each PROPERTY's initial predicate in turn, stopping at the first that is
\* false or raises
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1, 2}
Next == UNCHANGED x
NotZero == x # 0
NotOne == x # 1
NotTwo == x # 2
FailsOnZero == IF x = 0 THEN Assert(FALSE, "fails on 0") ELSE TRUE
Live == <>(x = 1)
====
