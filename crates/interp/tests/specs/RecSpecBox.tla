---- MODULE RecSpecBox ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
RECURSIVE R
R == WF_x(Next) /\ R
Spec == Init /\ [][Next]_x /\ R
====
