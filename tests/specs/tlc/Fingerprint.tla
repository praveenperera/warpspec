---- MODULE Fingerprint ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == x = 0 /\ TLCGet("config").fingerprint = "0"
Show == PrintT(TLCGet("config").fingerprint)
====
