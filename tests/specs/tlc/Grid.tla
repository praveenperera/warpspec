---- MODULE Grid ----
\* A state space of a few million states, large enough that a search runs past its first
\* progress report
EXTENDS Naturals
CONSTANTS N, M
VARIABLES x, y, z
TypeOK == x \in 0..N /\ y \in 0..N /\ z \in 0..M
Init == x = 0 /\ y = 0 /\ z = 0
Next == \/ x < N /\ x' = x + 1 /\ UNCHANGED <<y, z>>
        \/ y < N /\ y' = y + 1 /\ UNCHANGED <<x, z>>
        \/ z < M /\ z' = z + 1 /\ UNCHANGED <<x, y>>
====
