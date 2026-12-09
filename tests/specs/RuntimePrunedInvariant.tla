---- MODULE RuntimePrunedInvariant ----
\* TLC checks Inv on x = 1, which the CONSTRAINT prunes, and reports it violated; warpspec runs
\* an invariant's effects there without checking it, so it refuses one that may fail
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Con == x # 1
Inv == (x = 0) \/ (TLCSet(1, x) /\ x # 1)
====
