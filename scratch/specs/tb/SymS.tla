---- MODULE SymS ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Perms == Permutations(P)
Init == x = [p \in P |-> [i \in 1..70 |-> i % 5]]
Next == \E p \in P, j \in {1, 70} : x' = [x EXCEPT ![p][j] = (@ + 1) % 3]
Inv == \A p \in P : Len(x[p]) = 70
====
