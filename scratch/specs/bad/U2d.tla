---- MODULE U2d ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLES m, n
Init == m = <<{1}, TRUE>> /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ m' = IF n = 1 THEN <<7, TRUE, 0>> ELSE <<{1, 2}, FALSE>>
Inv == {1} \subseteq ({1} \cup m[1]) \/ TRUE
====
