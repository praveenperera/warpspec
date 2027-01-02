---- MODULE X07solo ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
B == x < 3 /\ x' = x + 1
A == x < 2 /\ ENABLED B /\ x' = x + 1
Next == A
Spec == Init /\ [][Next]_x /\ WF_x(A)
NoFair == Init /\ [][Next]_x
====
