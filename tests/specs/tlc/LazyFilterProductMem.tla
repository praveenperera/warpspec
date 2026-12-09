---- MODULE LazyFilterProductMem ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = IF <<1,1>> \in {p \in (1..20) \X (1..20) : TRUE} THEN 1 ELSE 2
Inv == x # 2
====
