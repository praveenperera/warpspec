---- MODULE PrunedViol ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 5}
Next == x' = x + 1
C == x < 1
Inv == x # 1
====
