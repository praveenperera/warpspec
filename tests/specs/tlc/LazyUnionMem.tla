---- MODULE LazyUnionMem ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = IF 5 \in UNION {1..30, 31..60} THEN 1 ELSE 2
Inv == x # 2
====
