---- MODULE LevelFailures ----
\* one level holds a kept state x = 3, a pruned state x = 4 and a deadlock at x = 2, so every
\* search mode must weigh them together
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 2}
        \/ x = 1 /\ x' \in {3, 4}
Bound == x <= 3
Inv == x # 4
Early == x # 3
Late == x # 4
====
