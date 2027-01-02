---- MODULE s_Hg14 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
f == [b \in 1..2 |-> TRUE \/ TRUE]
Init == x = 0
Next == x < 2 /\ f[1] = TRUE /\ (\E q \in {f} : q = q) /\ f[1] /\ x' = x + 1
====
