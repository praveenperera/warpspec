---- MODULE InitPruned ----
EXTENDS Naturals
VARIABLE x
Init == x = 0 \/ x = 1 \/ x = (1 \div 0)
Next == UNCHANGED x
Keep == x = 0
Inv == x = 0
====
