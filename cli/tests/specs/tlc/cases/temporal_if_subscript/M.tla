---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Name == IF x = 1 THEN "one" ELSE "zero"
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == WF_Name(Next)
====
