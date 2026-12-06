---- MODULE LiveRuntimeReturn ----
\* a cycle back to the initial state, which is not new even once the liveness search's
\* fingerprint map spills it to a run, so its invariants are not checked again
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == IF x < 100 THEN x' = x + 1 ELSE x' = 0
Inv == x # 0 \/ TLCGet("level") = 1
TypeOK == x \in 0..100
Returns == <>(x = 0)
====
