---- MODULE CoupledBig ----
EXTENDS TLC
CONSTANTS a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5
VARIABLE r
A == {a1, a2, a3, a4, a5, a6}
B == {b1, b2, b3, b4, b5}
Init == r = {}
Next == \E a \in A, b \in B : <<a, b>> \notin r /\ r' = r \cup {<<a, b>>}
Perms == Permutations(A) \cup Permutations(B)
====
