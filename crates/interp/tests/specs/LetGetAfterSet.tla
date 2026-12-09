---- MODULE LetGetAfterSet ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
Next == LET v == TLCGet(0) IN v = 0 /\ TLCSet(0, 1) /\ x' = v
Inv == x # 1
====
