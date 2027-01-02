---- MODULE CountReg ----
EXTENDS Integers, TLC, Randomization
VARIABLE s
ASSUME TLCSet(1, 0)
Init == \E n \in 1..3 : TLCSet(1, TLCGet(1) + 1) /\ s = n * 10 + TLCGet(1)
Next == s' = s + 1 /\ s < 36
Inv == s < 35
====
