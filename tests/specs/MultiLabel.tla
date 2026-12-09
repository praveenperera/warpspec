---- MODULE MultiLabel ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == (x = 0 \/ x < 1 \/ x <= 0) /\ x' = 1
Next == A \/ B
====
