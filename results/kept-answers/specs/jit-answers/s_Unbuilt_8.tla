---- MODULE s_Unbuilt_8 ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
A(f) == (\E h \in {[S \in SUBSET {1}, i \in {1} |-> f]} : h[{1}, 1][1] = TRUE) /\ \E g \in {f} : g[1]
Init == x = 0
Next == A([b \in 1..2 |-> TRUE \/ TRUE]) /\ UNCHANGED x
====
