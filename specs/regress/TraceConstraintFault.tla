---- MODULE TraceConstraintFault ----
\* Next steps x by 1 to 3 at once, and the CONSTRAINT raises an error on the successor x = 4,
\* which Next built: TLC counts that successor as generated, and its trace ends at it
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \E i \in 1..3 : x' = x + i
Check == IF x = 4 THEN Assert(FALSE, "constraint failed") ELSE x < 6
====
