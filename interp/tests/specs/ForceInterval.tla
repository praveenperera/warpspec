---- MODULE ForceInterval ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ ToString(TLCEval(1..2)) = "1..2"
====
