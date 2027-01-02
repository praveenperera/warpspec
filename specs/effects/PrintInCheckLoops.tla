---- MODULE PrintInCheckLoops ----
EXTENDS Naturals, TLC
VARIABLES msgs, n
Init == msgs = {} /\ n = 0
Send == n < 3 /\ msgs' = msgs \cup {n} /\ n' = n + 1
Recv == \E m \in msgs : PrintT(<<"recv", m>>) /\ msgs' = msgs \ {m} /\ n' = n
Next == Send \/ Recv
Con == \A m \in msgs : PrintT(<<"con", m, n>>) /\ m < 2
Inv == \E m \in msgs \cup {9} : PrintT(<<"inv", m, n>>) /\ m = 9
====
