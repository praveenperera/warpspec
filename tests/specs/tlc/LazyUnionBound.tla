---- MODULE LazyUnionBound ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = Cardinality(UNION {1..30, 31..60})
Inv == TRUE
====
