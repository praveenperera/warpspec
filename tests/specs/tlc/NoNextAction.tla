---- MODULE NoNextAction ----
\* the SPECIFICATION conjoins Init with a state predicate, ENABLED N, and no [][Next]_v
VARIABLE x
Init == x = 0
N == x' = 1
Spec == Init /\ (ENABLED N)
====
