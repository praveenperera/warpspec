---- MODULE InitPropThenInv ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Early == x # 0
Inv == x # 1
====
