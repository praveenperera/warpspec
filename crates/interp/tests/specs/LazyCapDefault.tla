---- MODULE LazyCapDefault ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = IF <<1,1>> \in ((1..1100) \X (1..1000)) \cap ((1..1000) \X (1..1100)) THEN 1 ELSE 2
Inv == x # 2
====
