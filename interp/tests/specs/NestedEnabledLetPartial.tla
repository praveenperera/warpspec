---- MODULE NestedEnabledLetPartial ----
VARIABLE x
Init == x = 0
Test == LET Q == x' IN ENABLED ((x' = 1 \/ x' = 2) /\ Q = 2)
Next == x' = 0 /\ ~Test
====
