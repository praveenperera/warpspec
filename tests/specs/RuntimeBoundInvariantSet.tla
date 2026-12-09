---- MODULE RuntimeBoundInvariantSet ----
\* TLC checks the invariants on x = 2, which the CONSTRAINT bound prunes, so Touch sets
\* register 0 to 2 and the second branch reaches x = 1, violating Safe; the slot drops x = 2
\* before Touch runs, so warpspec refuses an invariant with effects beside a bound
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' = 2
        \/ x = 0 /\ TLCGet(0) = 2 /\ x' = 1
Con == x <= 1 /\ x # -1
Touch == TLCSet(0, x)
Safe == x # 1
====
