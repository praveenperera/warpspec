---- MODULE LazyFiltSubsetMemErr ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = IF {"a"} \in {s \in SUBSET (1..3) : Cardinality(s) = 2} THEN 1 ELSE 2
Inv == TRUE
====
