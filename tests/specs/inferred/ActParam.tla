---- MODULE ActParam ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, s
Init == x = 1 /\ s = 0
Inv == x \in 0..3
Keep(A) == s = 0 /\ A /\ s' = s
Flip(i) == x' = (x + i) % 4
Run(A, B) == A \/ (B /\ UNCHANGED s)
Wrap(A) == Run(Keep(A), A)
Next == \E i \in 1..2 : Wrap(Flip(i))
====
