---- MODULE LiveInitPrint ----
\* TLC stops at x = 0's failed initial property before Init prints for x = 1
EXTENDS Integers, TLC
VARIABLE x
Init == \E i \in {0, 1}: PrintT(i) /\ x = i
Next == UNCHANGED x
Initially == x # 0
Live == <>(x = 1)
====
