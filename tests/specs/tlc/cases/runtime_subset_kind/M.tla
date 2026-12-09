---- MODULE M ----
VARIABLE x
Init == x = {TRUE}
Next == UNCHANGED x
Inv == ~(x \subseteq {1})
====
