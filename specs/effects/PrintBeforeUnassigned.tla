---- MODULE PrintBeforeUnassigned ----
\* A successor that leaves y unassigned ends the check after the lines of the one before it
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x < 2
        /\ x' \in {x + 1, x + 2}
        /\ IF x' < 3 THEN y' = x' ELSE PrintT(<<"no y from", x>>)
Inv == PrintT(<<"inv", x>>)
====
