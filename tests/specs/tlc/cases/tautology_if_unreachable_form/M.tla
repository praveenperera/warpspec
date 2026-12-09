---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == TRUE \/ <><<Next>>_x
====
