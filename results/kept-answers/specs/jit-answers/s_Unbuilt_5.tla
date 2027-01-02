---- MODULE s_Unbuilt_5 ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == (\E g \in {LET h == [b \in 1..2 |-> TRUE \/ TRUE] IN IF h[2] THEN h ELSE h} : g[1]) /\ UNCHANGED x
====
