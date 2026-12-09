---- MODULE Properties ----
\* The PROPERTY conjuncts TLC checks as it searches: a state predicate on the initial states
\* and [][A]_v on every step, each reported under the definition it is the body of
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y \in {0, 1}
Next == x' = x + 1 /\ y' = y
Spec == Init /\ [][Next]_<<x, y>>
Lim == x < 5
Small == [][x' < 3]_x
YZero == y = 0
Both == YZero /\ Small
====
