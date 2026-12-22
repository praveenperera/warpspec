---- MODULE DotLabelsSplit ----
EXTENDS Naturals
CONSTANT RM
VARIABLES st, n
Init == st = [r \in RM |-> "w"] /\ n = 0
RMPrepare(r) == st[r] = "w" /\ st' = [st EXCEPT ![r] = "p"] /\ UNCHANGED n
Send(a, b) == n < 1 /\ a # b /\ n' = n + 1 /\ UNCHANGED st
Done == n = 1 /\ (\A r \in RM : st[r] = "p") /\ n' = 2 /\ UNCHANGED st
Next == (\E r \in RM : RMPrepare(r)) \/ (\E a, b \in RM : Send(a, b)) \/ Done
====
