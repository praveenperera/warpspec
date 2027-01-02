---- MODULE NewSym ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS P
VARIABLES m, n
Sym == Permutations(P)
New(i) == {[p |-> i, k |-> n]}
Init == m = {} /\ n = 0
Inv == \A i \in P : m \cap New(i) = {} /\ m \cup New(i) # m
Next == n < 4 /\ n' = n + 1 /\ \E i \in P : m' = m \cup New(i)
====
