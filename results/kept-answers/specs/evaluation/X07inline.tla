---- MODULE X07inline ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
B == x < 3 /\ x' = x + 1
A == x < 2 /\ ENABLED (x' = x + 1) /\ x' = x + 1
Next == A \/ (x = 2 /\ x' = 0)
Spec == Init /\ [][Next]_x /\ WF_x(A)
NoFair == Init /\ [][Next]_x
Live == []<>(x = 2)
====
