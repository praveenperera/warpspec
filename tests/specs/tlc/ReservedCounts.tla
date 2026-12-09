---- MODULE ReservedCounts ----
EXTENDS TLC, Integers
VARIABLE x
ASSUME TLCSet("s:_possible", [P |-> -2])
Init == x = 0
Next == UNCHANGED x
P == x = 0
====
