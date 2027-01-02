---- MODULE s_Ht20 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x < 2 /\ (\E g \in {[S \in SUBSET {1} |-> TRUE \/ TRUE]} : g[{}]) /\ x' = x + 1
====
