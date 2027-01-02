---- MODULE PostconditionReadsRegister ----
EXTENDS Integers, TLC

VARIABLE x
ASSUME TLCSet(1, 0)

Init == x = 0
Next == TLCSet(1, TLCGet(1) + 1) /\ x < 3 /\ x' = x + 1
Done == PrintT(<<"post", TLCGet(1)>>) /\ TLCGet(1) = 4
====
