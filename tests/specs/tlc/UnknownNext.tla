---- MODULE UnknownNext ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE Assert(FALSE, "LATE") /\ UNCHANGED x
P == IF x = 0 THEN TRUE ELSE x \in 1
====
