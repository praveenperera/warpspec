---- MODULE s_Unbuilt_7 ----
EXTENDS Naturals, Sequences, TLC
F == [S \in SUBSET {1} |-> TRUE \/ TRUE]
VARIABLE x
Init == F[{}] /\ x = 0
Next == UNCHANGED x
====
