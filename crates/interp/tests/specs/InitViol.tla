---- MODULE InitViol ----
VARIABLE x
Init == x \in {0, 1, 2}
Next == x' = x
Inv == x # 1
====
