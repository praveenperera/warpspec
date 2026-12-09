---- MODULE PossibleCounts ----
\* _Counts sums the counts each of TLC's workers keeps: every worker holds each initial
\* state's, and the workers split the successors
EXTENDS Naturals, TLC, _Possible
VARIABLE x
Init == x \in {0, 1}
Next == x < 6 /\ x' = x + 2
Stuck == FALSE /\ UNCHANGED x
Zero == x = 0
Step == x' = x + 2
Counts == PrintT(_Counts)
====
