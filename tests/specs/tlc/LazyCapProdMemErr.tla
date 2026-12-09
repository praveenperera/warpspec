---- MODULE LazyCapProdMemErr ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = IF <<1, "a">> \in ((1..2) \X (1..2)) \cap ((2..2) \X (1..2)) THEN 1 ELSE 2
Inv == TRUE
====
