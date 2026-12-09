---- MODULE LetTrace ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == LET A == TLCSet(0, TLCGet(0) + 1) IN TLCSet(0, 0) /\ A /\ A /\ (x = 0 \/ TLCGet(0) = 2)
====
