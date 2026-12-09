---- MODULE LazyFilterIntervalBound ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = IF 5 \in {i \in 1..100 : TRUE} THEN 1 ELSE 2
Inv == x # 2
====
