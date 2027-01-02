---- MODULE D ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in {1, 2, 3}
Inv == x # 1
====
