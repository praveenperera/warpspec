---- MODULE PostChecks ----
EXTENDS TLC
Says == PrintT("checks") /\ TRUE
Fails == PrintT(TLCGet("diameter")) /\ FALSE
====
