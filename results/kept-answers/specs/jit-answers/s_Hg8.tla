---- MODULE s_Hg8 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
f == [b \in 1..2 |-> TRUE \/ TRUE]
Init == x = 0
Next == x < 2 /\ f[1] /\ f[2] /\ x' = x + 1
====
