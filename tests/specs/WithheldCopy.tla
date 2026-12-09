---- MODULE WithheldCopy ----
\* Depth 1 breaks Second at its very first state, then reaches over 100,000 more, and its
\* last is (b, 800, 1), a SYMMETRY copy of the visited (a, 800, 1) that breaks First. TLC
\* never checks the copy, so it reports Second
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES x, p, j
Init == x = a /\ p \in 1..1100 /\ j = 0
New == j = 0 /\ p < 1100 /\ x' = a /\ p' = p /\ j' \in 1..128
Copy == j = 0 /\ p = 1100 /\ x' = b /\ p' = 800 /\ j' = 1
Stay == j > 0 /\ UNCHANGED <<x, p, j>>
Next == New \/ Copy \/ Stay
TypeOK == x \in {a, b} /\ p \in 1..1100 /\ j \in 0..128
First == x = a
Second == ~(p = 1 /\ j = 1)
Perms == Permutations({a, b})
====
