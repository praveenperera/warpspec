---- MODULE ContinueDeadlock ----
\* One invariant violation and two deadlocks: x = 11 at depth 2 and x = 5 at depth 6
EXTENDS Naturals

VARIABLE x

Init == x \in {0, 10}

Next == \/ x \in 1..4 /\ x' = x + 1
        \/ x = 0 /\ x' = 1
        \/ x = 10 /\ x' = 11

NotTwo == x # 2
====
