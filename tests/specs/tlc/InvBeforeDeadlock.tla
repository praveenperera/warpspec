---- MODULE InvBeforeDeadlock ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x \in {0, 1}
Next == x = 0 /\ x' = 2
Inv == x # 2
Seen == x = 2
Never == x = 3
\* one-worker TLC expands x = 0 first and stops at its successor x = 2, before it reaches
\* the deadlock at x = 1: 3 generated, 3 distinct, 1 queued, at depth 2
====
