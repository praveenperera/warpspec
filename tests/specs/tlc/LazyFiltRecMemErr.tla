---- MODULE LazyFiltRecMemErr ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = IF [a |-> 1, b |-> "x"] \in {r \in [a : 1..2, b : 1..2] : r.a = 2} THEN 1 ELSE 2
Inv == TRUE
====
