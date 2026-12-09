---- MODULE AfterAssigned ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCSet(0,0)
Init == x = 0
Next == /\ x < 2
        /\ x' = x + 1
        /\ (TLCSet(0,TLCGet(0)+1) \/ TLCSet(0,TLCGet(0)+1))
Inv == x # 2 \/ TLCGet(0) = 3
====
