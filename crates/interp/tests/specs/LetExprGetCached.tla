---- MODULE LetExprGetCached ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
Next == x' = (LET v == TLCGet(0) IN IF v = 0 /\ TLCSet(0, 1) THEN v ELSE 2)
Inv == x = 0
====
