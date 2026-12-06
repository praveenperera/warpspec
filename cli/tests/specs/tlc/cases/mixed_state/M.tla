---- MODULE M ----
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == x \in {TRUE, 1}
====
