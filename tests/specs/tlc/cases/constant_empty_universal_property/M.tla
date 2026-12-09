---- MODULE M ----
VARIABLE x
Init == x = 0
Next == x' = x
Prop == \A i \in {}: i = i
====
