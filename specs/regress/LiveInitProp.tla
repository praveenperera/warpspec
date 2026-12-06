---- MODULE LiveInitProp ----
\* TLC checks each initial state's invariants, then its initial properties, and stops at
\* the first failure: Initially fails on x = 0 before the invariant prints x = 1
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == PrintT(x) /\ x # 1
Initially == x # 0
Live == []<>(x = 0)
====
