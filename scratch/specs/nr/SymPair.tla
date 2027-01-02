---- MODULE SymPair ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Perms == Permutations(P)
Init == x = [k \in P \X (1..1350) |-> k[2]]
Next ==
  \E j \in 1..2, k \in P : x' = [x EXCEPT ![k, j] = 1]
Inv == \A k \in P : x[k, 7] = 7
====
