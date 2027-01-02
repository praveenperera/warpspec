---- MODULE PrintInIntervalLoop ----
EXTENDS Naturals, Sequences, TLC
VARIABLES q, n
Init == q = <<>> /\ n = 0
Send == n < 3 /\ q' = Append(q, n) /\ n' = n + 1
Recv == q # <<>> /\ PrintT(<<"got", Head(q)>>) /\ q' = Tail(q) /\ n' = n
Look == \E i \in 1..Len(q) : PrintT(<<"at", i, q[i]>>) /\ UNCHANGED <<q, n>>
Next == Send \/ Recv \/ Look
====
