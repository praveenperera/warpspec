---- MODULE UnionSame ----
\* nothing is appended
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
Next == n < 1 /\ n' = 1 /\ x' = x \cup x
====
