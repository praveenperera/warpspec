---- MODULE LazyMixedCupFilterAssign ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in {p \in {0} \cup ((1..2) \X (1..2)) : TRUE}
Inv == TRUE
====
