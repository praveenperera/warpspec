---- MODULE RegisterInLoop ----
EXTENDS Naturals, TLC
VARIABLES msgs, n
Init == msgs = {} /\ n = 0 /\ TLCSet(1, 0)
Send == n < 3 /\ msgs' = msgs \cup {n} /\ n' = n + 1
Recv == \E m \in msgs : TLCSet(1, TLCGet(1) + 1) /\ msgs' = msgs \ {m} /\ n' = n
Next == Send \/ Recv
Inv == TLCGet(1) < 9
====
