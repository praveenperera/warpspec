---- MODULE LetGlobal ----
EXTENDS Naturals, TLC
VARIABLE x
Inc == TLCSet(0, TLCGet(0) + 1)
Init == x = 0
Next == x' = 1
Inv == LET A == Inc IN TLCSet(0, 0) /\ A /\ A /\ (x = 0 \/ TLCGet(0) = 2)
====
