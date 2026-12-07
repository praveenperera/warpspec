---- MODULE LetAssume ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME LET A == TLCSet(1, TLCGet(1) + 1) IN TLCSet(1, 0) /\ A /\ A /\ TLCGet(1) = 1
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
