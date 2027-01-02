---- MODULE s_Ht4 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x < 2 /\ (CHOOSE g \in UNION {{[b \in 1..2 |-> TRUE \/ TRUE]}} : TRUE)[1] /\ x' = x + 1
====
