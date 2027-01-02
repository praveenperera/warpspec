---- MODULE SymV ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Perms == Permutations(P)
Init == x = [i \in 1..70 |-> CHOOSE p \in P : TRUE]
Next == \E p \in P, j \in {1, 70} : x' = [x EXCEPT ![j] = p]
Inv == x[1] \in P
====
