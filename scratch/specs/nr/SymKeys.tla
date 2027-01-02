---- MODULE SymKeys ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Perms == Permutations(P)
Init == x = [k \in P |-> [i \in 1..1350 |-> i]]
Next ==
  \E j \in 1..2, k \in P : x' = [x EXCEPT ![k][j] = 1]
Inv == \A k \in P : Len(x[k]) = 1350
====
