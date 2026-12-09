---- MODULE SimWorkerActual ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Show == PrintT(TLCGet("stats").traces) /\ PrintT(TLCGet("config").traces) /\ TLCGet("stats").traces = TLCGet("config").traces
====
