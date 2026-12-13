---- MODULE ReplayRoom ----
\* Each action fits the trace limit. Inv raises on the first successor, so TLC
\* replays the step and keeps ten million states, past a tight memory limit
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E i \in 0..9 : x = 0 /\ x' \in (i * 1000000 + 1)..((i + 1) * 1000000)
F == [i \in {0} |-> 0]
Inv == IF x = 1 THEN F[x] = 0 ELSE TRUE
====
