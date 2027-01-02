---- MODULE X07inv ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
B == x < 3 /\ x' = x + 1
A == x < 2 /\ TRUE /\ x' = x + 1
Next == A \/ (x = 2 /\ x' = 0)
Inv == x < 3 => ENABLED B
NoFair == Init /\ [][Next]_x
====
