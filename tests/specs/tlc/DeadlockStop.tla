---- MODULE DeadlockStop ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 2, 3}
        \/ x \in {1, 3} /\ x' = x + 10
        \/ x = 11 /\ x' = 11
Inv == x # 13
Seen == x = 11
Late == x = 13
\* one-worker TLC expands x = 1 to x = 11, then stops at the deadlock at x = 2, before it
\* reaches x = 13: 5 generated, 5 distinct, 2 queued, at depth 3
====
