---- MODULE LetInit ----
EXTENDS Naturals, TLC
VARIABLE x
Init == LET A == TLCSet(0, TLCGet(0) + 1) IN TLCSet(0, 0) /\ A /\ A /\ x = TLCGet(0)
Next == UNCHANGED x
Inv == x # 2
====
