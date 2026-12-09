---- MODULE Counter ----
\* A counter that stops at 2: weak fairness takes it there, while without fairness it may
\* stutter at 0 forever, and with CHECK_DEADLOCK its end is a deadlock TLC reports before
\* any liveness verdict
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Unfair == Init /\ [][Next]_x
Done == <>(x = 2)
====
