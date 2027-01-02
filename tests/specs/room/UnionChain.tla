---- MODULE UnionChain ----
\* the first union's result is the second's receiver
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
Next == n < 1 /\ n' = 1 /\ x' = (x \cup {i + 30 : i \in x}) \cup {1, 50}
====
