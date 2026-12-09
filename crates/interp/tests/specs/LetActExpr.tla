---- MODULE LetActExpr ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ LET A == TLCSet(0, TLCGet(0) + 1) IN x' = (IF TLCSet(0, 0) /\ A /\ A THEN TLCGet(0) ELSE 9)
Inv == x # 2
====
