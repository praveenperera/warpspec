---- MODULE OverflowOrbit ----
\* Under the symmetry (2, 3, b) is a copy of (2, 3, a), which the first initial state reaches
\* first, so TLC never checks it and Inv, which it breaks, holds. A search whose bounded buffers
\* drop (2, 3, a) must not take the copy for a new orbit: it stops on the full buffer
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES q, i, p
TypeOK == /\ q \in 0..2 /\ i \in 0..3 /\ p \in {a, b}
Init == /\ q \in 0..1 /\ i = 0 /\ p = a
Wide == /\ q = 0 /\ q' = 2 /\ i' \in 1..3 /\ p' = a
Copy == /\ q = 1 /\ q' = 2 /\ i' = 3 /\ p' = b
Next == Wide \/ Copy
Inv == p = a
Perms == Permutations({a, b})
====
