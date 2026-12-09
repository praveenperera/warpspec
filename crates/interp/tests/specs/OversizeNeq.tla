---- MODULE OversizeNeq ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x /\ (0..2147483647) # (0..5)
====
