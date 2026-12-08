---- MODULE ViewPrunedSucc ----
\* Under VIEW x the CONSTRAINT (or ACTION_CONSTRAINT) prunes A's successor <<1, 1>>, but
\* TLC's replay walks Next with neither, so its lasso steps to that pruned state, the first
\* Next generates in the view of the kept <<1, 2>>, and closes with C from it
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y \in {0, 1}
A == x = 0 /\ x' = 1 /\ y' = 1
B == x = 0 /\ x' = 1 /\ y' = 2
C == x = 1 /\ x' = 0 /\ y' = 0
Next == A \/ B \/ C
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == []<>(y = 5)
View == x
Constr == y # 1
ActConstr == y' # 1
====
