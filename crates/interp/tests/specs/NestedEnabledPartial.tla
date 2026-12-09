---- MODULE NestedEnabledPartial ----
VARIABLE x
Init == x = 0
Test(p) == ENABLED ((x' = 1 \/ x' = 2) /\ p = 2)
Next == x' = 0 /\ ~Test(x')
====
