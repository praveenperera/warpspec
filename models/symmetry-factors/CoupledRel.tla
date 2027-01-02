---- MODULE CoupledRel ----
EXTENDS TLC
CONSTANTS a1, a2, a3, b1, b2, b3
VARIABLE r
A == {a1, a2, a3}
B == {b1, b2, b3}
Init == r = {}
Next == \E a \in A, b \in B : <<a, b>> \notin r /\ r' = r \cup {<<a, b>>}
Perms == Permutations(A) \cup Permutations(B)
====
