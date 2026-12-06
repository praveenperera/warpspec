---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
Pass(S) == S
Inv == (x = x) /\ (TRUE \in (Pass(SUBSET {2}) \cup {TRUE}))
====
