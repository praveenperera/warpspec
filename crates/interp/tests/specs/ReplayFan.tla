---- MODULE ReplayFan ----
\* x = 0 has 3,000 successors and Inv fails to evaluate on the first, x = 1: TLC replays the
\* step, keeping every successor, and exits 76 with 3,001 distinct states and 2,999 queued
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' \in 1..3000 ELSE UNCHANGED x
F == [i \in {0} |-> 0]
Inv == IF x = 1 THEN F[x] = 0 ELSE TRUE
====
