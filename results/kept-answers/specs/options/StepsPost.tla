---- MODULE StepsPost ----
EXTENDS TLC
Holds == TLCGet("distinct") = 7
Fails == TLCGet("distinct") = 8
====
