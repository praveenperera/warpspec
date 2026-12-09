---- MODULE EarlyInit ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
P == IF x = 0 THEN Assert(FALSE, "FIRST") ELSE x \in 1
Inv == x # 1
====
