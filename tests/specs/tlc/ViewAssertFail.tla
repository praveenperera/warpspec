---- MODULE ViewAssertFail ----
\* Expanding x = 1, A queues x = 3 before B's Assert stops TLC (exit 14), which never counts
\* C's x = 11: 5 states generated and distinct, x = 2, x = 10 and x = 3 on the queue, depth 2
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
A == x < 3 /\ x' = x + 2
B == x = 1 /\ Assert(FALSE, "boom") /\ x' = 7
C == x < 3 /\ x' = x + 10
Next == A \/ B \/ C
V == x
Inv == TRUE
====
