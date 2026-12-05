---- MODULE PlainOr ----
VARIABLE x
Init == x = 0
Next == x' = x /\ (x = 0 \/ x = 0)
====
