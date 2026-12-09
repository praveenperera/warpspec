---- MODULE RecSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
RECURSIVE R
R == R
Spec == Init /\ [][Next]_x /\ R
====
