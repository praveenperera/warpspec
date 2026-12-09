---- MODULE LazyFilterIntervalState ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = IF 5 \in {i \in 1..100 : x = 0} THEN 1 ELSE 2
====
