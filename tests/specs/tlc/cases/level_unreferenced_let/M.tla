---- MODULE M ----

VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET A == x IN FALSE
====
