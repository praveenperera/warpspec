---- MODULE LazyUnionLitProd ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = IF <<5, 2>> \in UNION {(1..20) \X {1}, (1..20) \X {2}, (1..20) \X {3}} THEN 1 ELSE 2
Inv == TRUE
====
