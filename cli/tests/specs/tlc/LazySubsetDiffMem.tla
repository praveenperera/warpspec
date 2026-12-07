---- MODULE LazySubsetDiffMem ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = IF {1} \in (SUBSET (1..10)) \ {{2}} THEN 1 ELSE 2
Inv == x # 2
====
