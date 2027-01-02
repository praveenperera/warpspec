---- MODULE CoupledFun ----
EXTENDS TLC
CONSTANTS a1, a2, a3, b1, b2, b3
VARIABLE f
A == {a1, a2, a3}
B == {b1, b2, b3}
Init == f \in [A -> B]
Next == UNCHANGED f
Perms == Permutations(A) \cup Permutations(B)
====
