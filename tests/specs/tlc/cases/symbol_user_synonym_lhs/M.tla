---- MODULE M ----

VARIABLE x
Init == x = 0
Next == UNCHANGED x
a \leq b == a = a
R(a,b) == a = b
Inv == x \leq 1
====
