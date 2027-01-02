---- MODULE s_Hq7 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
P[i \in 0..3] == IF i = 0 THEN TRUE \/ TRUE ELSE P[i-1]
Init == x = 0
Next == x < 2 /\ P[3] /\ x' = x + 1
====
