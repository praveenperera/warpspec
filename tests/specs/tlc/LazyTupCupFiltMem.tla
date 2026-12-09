---- MODULE LazyTupCupFiltMem ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
T == <<(1..6) \X (1..5), (7..12) \X (1..5)>>
Init == x = 0
Next == x = 0 /\ x' = IF <<1, 1>> \in {p \in T[1] \cup T[2] : TRUE} THEN 1 ELSE 2
Inv == TRUE
====
