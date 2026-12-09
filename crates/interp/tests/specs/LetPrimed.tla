---- MODULE LetPrimed ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ LET A == TLCSet(0, TLCGet(0) + 1) /\ x' = x' IN TLCSet(0, 0) /\ x' = 5 /\ A /\ A /\ TLCGet(0) = 2
Inv == TRUE
====
