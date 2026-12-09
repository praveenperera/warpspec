---- MODULE NestedEnabledLet ----
VARIABLE x
Init == x = 0
Test(p) == LET Q == p IN (Q = 0) /\ ENABLED (x' = 1 /\ Q = 1)
Next == x' = 0 /\ ~Test(x')
====
