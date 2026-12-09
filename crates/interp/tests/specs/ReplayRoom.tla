---- MODULE ReplayRoom ----
\* x = 0 has 10,000,000 successors and Inv fails to evaluate on the first, x = 1: TLC
\* replays the step, keeping every successor, which a tight memory limit has no room for
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' \in 1..10000000 ELSE UNCHANGED x
F == [i \in {0} |-> 0]
Inv == IF x = 1 THEN F[x] = 0 ELSE TRUE
====
