---- MODULE InitReadsRegister ----
EXTENDS Integers, TLC

VARIABLE s

ASSUME TLCSet(1, 5)
Init == s \in 1..3 /\ s < TLCGet(1)
Next == s < 6 /\ s' = s + 1
Small == s < 5
====
