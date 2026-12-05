---- MODULE LivePrunedOrder ----
\* the CONSTRAINT prunes x = 0, whose initial property TLC checks before the kept x = 1's invariant
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == TLCGet("level") > 0 /\ UNCHANGED x
Bound == x = 1
Inv == x # 1
Initially == x # 0
Live == <>(x = 1)
====
