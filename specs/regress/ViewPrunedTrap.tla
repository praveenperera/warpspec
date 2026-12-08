---- MODULE ViewPrunedTrap ----
\* As ViewPrunedSucc, but C needs y = 2: TLC's replay steps to the pruned <<1, 1>>, from
\* which no successor is in the initial view, and fails to recover the next state
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y \in {0, 1}
A == x = 0 /\ x' = 1 /\ y' = 1
B == x = 0 /\ x' = 1 /\ y' = 2
C == x = 1 /\ y = 2 /\ x' = 0 /\ y' = 0
Next == A \/ B \/ C
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == []<>(y = 5)
View == x
Constr == y # 1
ActConstr == y' # 1
====
