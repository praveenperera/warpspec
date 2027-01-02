---- MODULE s_Unbuilt_6 ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
A(f) == <<DOMAIN f>>[1] = {1, 2} /\ \E g \in {f} : g[1]
Init == x = 0
Next == A([b \in 1..2 |-> TRUE \/ TRUE]) /\ UNCHANGED x
====
