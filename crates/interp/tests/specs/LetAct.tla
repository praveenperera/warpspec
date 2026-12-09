---- MODULE LetAct ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ LET A == TLCSet(0, TLCGet(0) + 1) IN TLCSet(0, 0) /\ A /\ A /\ x' = TLCGet(0)
Inv == x # 2
====
