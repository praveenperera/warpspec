---- MODULE NestedEnabledParamThunk ----
VARIABLE x
Init == x = 0
Test(p) == LET B == (p = 1) IN (p = 0) /\ ENABLED (x' = 1 /\ B)
Next == x' = 0 /\ ~Test(x')
====
