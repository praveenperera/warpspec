---- MODULE BeforeNext ----
\* the _POSSIBLE predicate fails on the successor x = 1 as TLC generates it, before Next
\* fails expanding it
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE Assert(FALSE, "NEXT ERROR") /\ UNCHANGED x
Witness == IF x = 1 THEN Assert(FALSE, "WITNESS ERROR") ELSE TRUE
====
