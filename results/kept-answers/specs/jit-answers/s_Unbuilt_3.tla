---- MODULE s_Unbuilt_3 ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == (IF x = 0 THEN [b \in 1..2 |-> TRUE \/ TRUE] ELSE <<TRUE>>)[1] /\ UNCHANGED x
====
