---- MODULE ConformChecks ----
\* Both initial states step to x = 2, from x = 1 by a step NotFromOne forbids; the atom of
\* the temporal property Eventually raises an error on every state, which TLC evaluates as it
\* adds an initial state, before its invariants and initial-state properties
EXTENDS Naturals
VARIABLE x
Init == x \in 0..1
Next == x < 2 /\ x' = 2
Spec == Init /\ [][Next]_x
NotFromOne == [][x # 1]_x
Eventually == <>(<<7, 8>>[x + 3] = 9)
Small == x < 5
MustBeOne == x = 1
====
