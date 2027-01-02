---- MODULE s_Hg10 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
f == [b \in 1..2 |-> TRUE \/ TRUE]
Init == x = 0
Next == x < 2 /\ {f} = {f} /\ f[1] /\ x' = x + 1
====
