---- MODULE ViewPrunedInit ----
\* Under VIEW x the CONSTRAINT prunes the initial state <<0, 0>>, but TLC recovers a lasso's
\* first state among Init's states with no CONSTRAINT, so it starts from <<0, 0>> rather
\* than the kept <<0, 3>> of its view; the ACTION_CONSTRAINT prunes nothing
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y \in {0, 3}
A == x = 0 /\ x' = 1 /\ y' = y + 1
C == x = 1 /\ x' = 0 /\ y' = 3
Next == A \/ C
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == []<>(y = 5)
View == x
Constr == y # 0
ActConstr == y' # 0
====
