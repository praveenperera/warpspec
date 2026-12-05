---- MODULE BeforeProperty ----
\* the _POSSIBLE predicate fails on the initial state before TLC checks the PROPERTY there
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == x = 1
Witness == IF x = 0 THEN Assert(FALSE, "WITNESS ERROR") ELSE TRUE
====
