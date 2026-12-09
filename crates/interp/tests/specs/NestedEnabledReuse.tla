---- MODULE NestedEnabledReuse ----
EXTENDS TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Test(p) == ENABLED (x' = 1 /\ p = 1 /\ y' = 2 /\ p = 1)
Next == x' = 0 /\ y' = 0 /\ Test(IF PrintT(<<"p", x'>>) THEN x' ELSE 0)
====
