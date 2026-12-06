---- MODULE LazyMixedCupExists ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ \E p \in {0} \cup ((1..2) \X (1..2)) : x' = 1
Inv == TRUE
====
