---- MODULE PossibleCounts ----
\* _POSSIBLE counts a state predicate on each state generated, each copy, and an action on each
\* step, and only where the constraints keep them
EXTENDS Naturals, TLC, _Possible
VARIABLE x

Init == x \in {0, 1} \/ x = 0

Next == \E d \in 1..2 : x' = (x + d) % 6

Keep == x # 5

Small == x < 3
Wraps == x' < x
Big == x = 4 /\ PrintT(<<"four", x>>)

Show == PrintT(_Counts)
====
