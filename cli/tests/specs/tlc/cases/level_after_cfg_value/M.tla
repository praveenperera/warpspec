---- MODULE M ----

VARIABLE x
Init == x = 0
Next == UNCHANGED x
I == x' = x
Inv == I
====
