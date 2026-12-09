---- MODULE OnlyPruned ----
\* The CONSTRAINT prunes the initial state's only successor, which TLC still ranks
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Keep == x = 0
====
