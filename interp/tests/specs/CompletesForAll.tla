---- MODULE CompletesForAll ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \A i \in 1..3: x' = x /\ (i = 1 \/ i /= 3 \/ x = 0)
====
