---- MODULE M ----
EXTENDS Naturals, Helper
VARIABLE x
Init == x = 0
Next == x' = x
A == 1
B == 2
Inv == x = 0 /\ K = 2
====
