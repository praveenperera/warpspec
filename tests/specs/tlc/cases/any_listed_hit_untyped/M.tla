---- MODULE M ----
EXTENDS TLC
CONSTANT U
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0 \/ U \notin {Any, U}
====
