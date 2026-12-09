---- MODULE FpDefault ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet("config").fingerprint
Next == UNCHANGED x
Inv == x = "-7992595565342442794"
====
