---- MODULE PossibleViewInit ----
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
V == 0
One == x = 1
Edge == x = 0 /\ x' = 1
====
