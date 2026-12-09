---- MODULE FullInit ----
\* four initial states, one pruned, against a level table of two slots: the invariant an
\* initial state fails must win over the full table, kept (FullInitKept.cfg) or pruned
\* (FullInitPruned.cfg)
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1, 2, 3}
Next == UNCHANGED x
Bound == x <= 2
Kept == x # 0
Pruned == x # 3
====
