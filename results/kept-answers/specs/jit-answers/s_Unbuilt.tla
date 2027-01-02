---- MODULE s_Unbuilt ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == (CHOOSE t \in {[b \in 1..2 |-> TRUE \/ TRUE]} \X {0} : TRUE)[1][1] /\ x = 0
Next == UNCHANGED x
====
