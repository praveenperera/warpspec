---- MODULE UnionOverlap ----
\* the added members the receiver has are not appended: twelve entries
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
Next == n < 1 /\ n' = 1 /\ x' = x \cup {i + 4 : i \in x}
====
