---- MODULE X07eqtrue ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
B == x < 3 /\ x' = x + 1
A == x < 2 /\ (ENABLED B) = TRUE /\ x' = x + 1
Next == A \/ (x = 2 /\ x' = 0)
Spec == Init /\ [][Next]_x /\ WF_x(A)
NoFair == Init /\ [][Next]_x
====
