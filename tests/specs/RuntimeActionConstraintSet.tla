---- MODULE RuntimeActionConstraintSet ----
\* TLC evaluates ACon only on a successor Con keeps, so x = 2 sets nothing and x = 1 is never
\* reached; the slot runs ACon's TLCSet before Con prunes, so warpspec refuses
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
Next == \/ x = 0 /\ x' = 2
        \/ x = 0 /\ TLCGet(0) = 1 /\ x' = 1
Con == x <= 1
ACon == TLCSet(0, 1)
Safe == x # 1
====
