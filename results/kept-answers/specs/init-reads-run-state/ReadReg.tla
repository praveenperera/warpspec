---- MODULE ReadReg ----
EXTENDS Integers, TLC, Randomization
VARIABLE s
ASSUME TLCSet(1, 5)
Init == s \in 1..3 /\ s < TLCGet(1)
Next == s < 6 /\ s' = s + 1
Inv == s < 5
====
