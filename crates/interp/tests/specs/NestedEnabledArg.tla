---- MODULE NestedEnabledArg ----
VARIABLE x
Init == x = 0
Test(p) == (p = 0) /\ ENABLED (x' = 1 /\ p = 1)
Next == x' = 0 /\ ~Test(x')
====
