---- MODULE B ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Bad(i) == IF i = 2 THEN Assert(FALSE, "second successor") ELSE TRUE
Step == x = 0 /\ x' \in {1, 2} /\ Bad(x')
Next == Step
Inv == x # 1
====
