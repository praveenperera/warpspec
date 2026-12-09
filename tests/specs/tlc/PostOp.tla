---- MODULE PostOp ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Two == x = 2
CfgPost == PrintT("cfg") /\ TLCGet("distinct") > 0
====
