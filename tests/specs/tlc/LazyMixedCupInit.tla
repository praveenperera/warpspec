---- MODULE LazyMixedCupInit ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x \in {0} \cup ((1..2) \X (1..2))
Next == UNCHANGED x
Inv == TRUE
====
