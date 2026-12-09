---- MODULE SimAllPruned ----
\* The CONSTRAINT prunes x = 0's only successor, x = 1. TLC's simulator checks that successor's
\* invariants before it calls x = 0 deadlocked: under SimAllPruned.cfg Inv fails there (exit 12,
\* behavior [0, 1]), and under SimAllPrunedDead.cfg nothing fails, so x = 0 is a deadlock
\* (exit 11, behavior [0])
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Small == x < 1
Inv == x < 1
Wide == x < 5
====
