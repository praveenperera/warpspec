---- MODULE s_Hd1 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
F == [S \in SUBSET {1} |-> TRUE \/ TRUE]
Init == x = 0
Next == x < 2 /\ F[{}] /\ x' = x + 1
====
