---- MODULE ViewPrunedCycle ----
\* As ViewPrunedSucc, with a third view only the kept <<1, 2>> reaches: a replay through
\* the pruned <<1, 1>> that takes the step to view 2, as TLC's cycle may, fails
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == x = 0 /\ x' = 1 /\ y' = 1
B == x = 0 /\ x' = 1 /\ y' = 2
C == x = 1 /\ x' = 0 /\ y' = 0
D == x = 1 /\ y = 2 /\ x' = 2 /\ y' = 0
E == x = 2 /\ x' = 0 /\ y' = 0
Next == A \/ B \/ C \/ D \/ E
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == []<>(y = 5)
View == x
Constr == y # 1
ActConstr == y' # 1
====
