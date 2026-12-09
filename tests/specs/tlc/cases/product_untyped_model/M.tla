---- MODULE M ----
CONSTANT U
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == U \notin {0} \X {0}
====
