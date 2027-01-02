---- MODULE ActInit ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, s
X0 == x \in 1..2
Both(P, Q) == P /\ Q
Init == Both(X0, s = 0)
Inv == x \in 0..3
Next == Both(x' = (x + 1) % 4, UNCHANGED s)
====
