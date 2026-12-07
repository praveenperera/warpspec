---- MODULE HiddenWitness ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == (x' = 1) \/ (x' = 2)
Good == x # 2
W == IF x = 1 THEN Assert(FALSE, "WITNESS") ELSE TRUE
====
