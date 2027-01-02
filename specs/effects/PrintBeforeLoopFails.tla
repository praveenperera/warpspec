---- MODULE PrintBeforeLoopFails ----
EXTENDS Naturals, TLC
VARIABLES msgs, n
Init == msgs = {} /\ n = 0
Send == n < 3 /\ msgs' = msgs \cup {n} /\ n' = n + 1
Recv == \E m \in msgs : PrintT(<<"recv", m, 4 \div (2 - m)>>) /\ msgs' = msgs \ {m} /\ n' = n
Next == Send \/ Recv
====
