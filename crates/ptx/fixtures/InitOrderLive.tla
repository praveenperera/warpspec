---- MODULE InitOrderLive ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
A == x # 1
B == x # 0
Live == []<>(x = 0)
====
