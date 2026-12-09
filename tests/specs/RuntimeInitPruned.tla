---- MODULE RuntimeInitPruned ----
\* Init's second branch reads a register the CONSTRAINT sets on the first initial state, which
\* TLC checks before it evaluates that branch
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == x = 0 \/ (x = 1 /\ TLCGet(1) = 5)
Next == x' = x
Con == TLCSet(1, 5)
====
