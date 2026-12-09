---- MODULE LazySubEqPerms5 ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = {}
Next == x' \subseteq {1, 2} /\ [i \in 1..5 |-> i] \in Permutations(1..5)
Inv == TRUE
====
