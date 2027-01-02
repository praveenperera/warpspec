---- MODULE C ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
First == x = 0 /\ x' \in {1, 3}
Second == x = 0 /\ Assert(FALSE, "second action") /\ x' = 2
Next == First \/ Second
Inv == x # 1
====
