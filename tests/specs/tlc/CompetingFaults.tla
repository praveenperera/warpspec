---- MODULE CompetingFaults ----
\* the _POSSIBLE predicate fails on the initial state, TLC's error there, before the
\* successor whose Next fails its Assert
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE Assert(FALSE, "NEXT ERROR") /\ UNCHANGED x
Witness == IF x = 0 THEN Assert(FALSE, "WITNESS ERROR") ELSE TRUE
====
