---- MODULE NextAfterPlain ----
VARIABLE x
Init == x = 0
Next == x' = x /\ (TRUE \/ TRUE)

====
