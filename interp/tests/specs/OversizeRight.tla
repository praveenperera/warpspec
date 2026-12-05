---- MODULE OversizeRight ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x /\ (0..5) = (0..2147483647)
====
