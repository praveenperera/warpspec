---- MODULE LaterSpan ----
\* x = 0's successors overflow a level table of two slots, and x = 1, later in the level, has a
\* pruned successor that fails Inv: the level must still expand x = 1, and its invariant win
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == \/ x = 0 /\ x' \in {2, 3, 4}
        \/ x = 1 /\ x' = 5
Bound == x < 5
Inv == x # 5
====
