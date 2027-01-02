---- MODULE PrintInInit ----
EXTENDS Integers, TLC

VARIABLE s

Init == s \in 1..3 /\ PrintT(s)
Next == s' = s + 1 /\ s < 6
Small == s < 5
====
