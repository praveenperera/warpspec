---- MODULE CdotSeq ----
\* two compositions in turn: the second follows the first's B and is walked after its A,
\* where TLC counts no successor of its first action
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' = x + 1
B == x' = x + 1
C == y' = y + 1
D == y' = y + 1
Next == x < 1 /\ (A \cdot B) /\ (C \cdot D)
Inv == y < 4
====
