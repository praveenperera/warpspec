---- MODULE ViewAtomsBranch ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x=0 /\ x' \in {1,2}) \/ (x=1 /\ x'=3) \/ (x \in {2,3} /\ x'=1) \/ (x=2 /\ x'=4) \/ (x=4 /\ x'=1)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
V == IF x = 3 THEN 2 ELSE x
P == <>[](x # 2)
====
