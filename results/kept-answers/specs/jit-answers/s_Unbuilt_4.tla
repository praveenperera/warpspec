---- MODULE s_Unbuilt_4 ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == (CHOOSE g \in (CHOOSE s \in SUBSET {[b \in 1..2 |-> TRUE \/ TRUE]} : s # {}) : TRUE)[1] /\ UNCHANGED x
====
