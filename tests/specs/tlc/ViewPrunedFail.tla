---- MODULE ViewPrunedFail ----
\* Expanding x = 1 keeps x = 4, then builds x = 101, which the CONSTRAINT prunes but TLC still
\* checks: Inv fails there (exit 12) with 6 states generated, x = 0's pruned x = 100 and x = 101
\* among them, 4 distinct and x = 3 and x = 4 on the queue, at depth 2
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x < 50 /\ (x' = x + 3 \/ x' = x + 100)
V == x
Inv == x # 101
C == x < 100
====
