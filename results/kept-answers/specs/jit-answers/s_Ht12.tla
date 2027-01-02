---- MODULE s_Ht12 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x < 2 /\ (CASE x < 9 -> [b \in 1..2 |-> TRUE \/ TRUE])[1] /\ x' = x + 1
====
