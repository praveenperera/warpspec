---- MODULE LazyUnionDedupMem ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = IF 5 \in UNION {{i : i \in 1..30}, {i : i \in 2..31}} THEN 1 ELSE 2
Inv == x # 2
====
