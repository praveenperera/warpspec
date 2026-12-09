---- MODULE PrunedBeforeStop ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x' = 1) \/ (x' = 2)
Keep == x # 1
I == x # 2
P == x = 2
====
