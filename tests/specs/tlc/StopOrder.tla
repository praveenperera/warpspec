---- MODULE StopOrder ----
\* x = 1 deadlocks and Boom's Assert fails from x = 2, both at depth 2; TLC's -continue
\* searches past neither, and expands x = 1 first, so it stops on the deadlock (exit 11)
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Dead == x = 1 /\ FALSE /\ x' = x
Inc == x = 0 /\ x' = 1
Path == x = 0 /\ x' = 2
Boom == x = 2 /\ Assert(FALSE, "late error") /\ x' = x
Next == Inc \/ Path \/ Dead \/ Boom
====
