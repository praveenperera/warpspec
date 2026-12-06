---- MODULE LazyUnionDedupCard ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = Cardinality(UNION {{i : i \in 1..30}, {i : i \in 2..31}})
Inv == x # 2
====
