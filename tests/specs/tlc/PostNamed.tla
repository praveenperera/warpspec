---- MODULE PostNamed ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
ASSUME TLCSet("s:demo", 17)
One == x = 1
NoRegisters == DOMAIN TLCGet("all:named") = {}
Show == PrintT(TLCGet("all:named"))
Step == x < 1 /\ TLCSet("s:step", x) /\ x' = x + 1
====
