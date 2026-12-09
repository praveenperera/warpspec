---- MODULE LetConstraint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Con == LET A == TLCSet(0, TLCGet(0) + 1) IN TLCSet(0, 0) /\ A /\ A /\ TLCGet(0) = 1
Inv == TRUE
====
