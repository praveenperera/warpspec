---- MODULE s_Unbuilt_2 ----
EXTENDS Naturals, Sequences, TLC
F == [S \in SUBSET {1} |-> TRUE \/ TRUE]
VARIABLE x
Init == x = 0
Next == F[{}] /\ UNCHANGED x
====
