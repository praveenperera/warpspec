---- MODULE LiveRuntimeInit ----
\* TLC checks the initial states' invariants one at a time and stops at the first that
\* fails, so the invariant never prints the state after it
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == PrintT(x) /\ x # 0
Returns == []<>(x = 0)
====
