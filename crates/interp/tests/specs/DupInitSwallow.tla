---- MODULE DupInitSwallow ----
EXTENDS Integers, TLC
VARIABLE x
Setup == TLCSet(0, 0)
Init == Setup /\ ((x = 0) \/ (x = 0))
Next == x' = 1
Allow == IF x = 0 THEN TLCSet(0, TLCGet(0) + 1) /\ TLCGet(0) = 2 ELSE TRUE
Safe == x = 0
====
