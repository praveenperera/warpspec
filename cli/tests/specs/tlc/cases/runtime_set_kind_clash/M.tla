---- MODULE M ----

VARIABLE x
Init == x = {}
Next == x' = {TRUE}
Inv == ~(1 \in x)
====
