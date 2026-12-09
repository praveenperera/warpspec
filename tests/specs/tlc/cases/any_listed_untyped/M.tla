---- MODULE M ----
EXTENDS TLC
CONSTANT U
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == U \notin {Any}
====
