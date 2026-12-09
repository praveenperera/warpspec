---- MODULE LazyFiltFunMemErr ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = IF [i \in 1..2 |-> IF i = 1 THEN 1 ELSE "a"] \in {f \in [1..2 -> 1..2] : f[1] = 2} THEN 1 ELSE 2
Inv == TRUE
====
