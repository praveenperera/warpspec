---- MODULE M ----
VARIABLE x
Init == x = 0
Next == x' = x
Prop == <> <<Next>>_(1)
====
