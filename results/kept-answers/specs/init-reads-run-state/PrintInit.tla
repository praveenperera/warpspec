---- MODULE PrintInit ----
EXTENDS Integers, TLC, Randomization
VARIABLE s
Init == s \in 1..3 /\ PrintT(s)
Next == s' = s + 1 /\ s < 6
Inv == s < 5
====
