---- MODULE s_Hl4 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x < 2 /\ LET f == [b \in 1..2 |-> TRUE \/ TRUE] IN <<DOMAIN f>>[1] = {1, 2} /\ \E g \in {f} : g[1] /\ x' = x + 1
====
