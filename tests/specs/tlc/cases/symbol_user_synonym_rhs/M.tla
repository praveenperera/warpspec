---- MODULE M ----

VARIABLE x
Init == x = 0
Next == UNCHANGED x
a \leq b == a = b
R(a,b) == a = a
Inv == R(x, 1)
====
