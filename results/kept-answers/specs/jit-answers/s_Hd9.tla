---- MODULE s_Hd9 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
F == [S \in SUBSET {1} |-> TRUE \/ TRUE]
Pick == CHOOSE f \in {F} : TRUE
Init == x = 0
Next == x < 2 /\ Pick[{}] /\ x' = x + 1
====
