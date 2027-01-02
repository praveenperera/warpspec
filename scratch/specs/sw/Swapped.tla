---- MODULE Swapped ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [p \in P |-> 1..1500]
Next == \E p \in P, j \in 1..2 : x' = [x EXCEPT ![p] = @ \ {j}]
Inv == \A p \in P : 9 \in x[p]
Sym == Permutations(P)
Seen == [p \in P |-> x[p] \cap 2..1500]
====
