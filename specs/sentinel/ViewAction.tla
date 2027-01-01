---- MODULE ViewAction ----
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = FALSE
Next == x' \in 0..3 /\ y' \in BOOLEAN
Key == x
Keep == x' <= 1
====
