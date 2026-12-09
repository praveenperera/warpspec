---- MODULE M ----
VARIABLE x
Init == x = 0
Next == x' = x
Prop == WF_(1)(Next)
====
