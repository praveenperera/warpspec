---- MODULE InitFirst ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
A == x # 1
B == x # 0
Never == x = 2
====
