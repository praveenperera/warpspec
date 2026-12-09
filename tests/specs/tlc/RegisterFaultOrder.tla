---- MODULE RegisterFaultOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
A == /\ x' = 1 /\ TLCSet(0, 1) /\ Assert(TLCGet(0) = 0, "register changed")
B == x' = 2 \div TLCGet(0)
Next == A \/ B
====
