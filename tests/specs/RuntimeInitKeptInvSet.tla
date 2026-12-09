---- MODULE RuntimeInitKeptInvSet ----
\* TLC checks Touch on x = 0 as Init finds it, so register 0 holds 1 when Init's second
\* branch reads it and x = 1 is an initial state; the run checks the kept states' invariants
\* after Init, so warpspec refuses
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(0, 0)
Init == (x = 0) \/ (TLCGet(0) = 1 /\ x = 1)
Next == x' = x
Touch == TLCSet(0, 1)
====
