---- MODULE LazyMixedCupFilter ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = IF 1 \in {p \in {1} \cup ((1..2) \X (1..2)) : TRUE} THEN 1 ELSE 2
Inv == x # 2
====
