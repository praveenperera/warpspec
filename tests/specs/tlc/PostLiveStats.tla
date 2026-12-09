---- MODULE PostLiveStats ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
L == <>[](x = 0)
Show == PrintT(TLCGet("generated")) /\ PrintT(TLCGet("diameter"))
====
