---- MODULE ViewPass ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ (x = 2 /\ x' = 2)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
V == x % 2
P == []<>(x = 0)
====
