---- MODULE PrintInUniversalAction ----
EXTENDS Naturals, TLC
VARIABLES msgs, n
Init == msgs = {} /\ n = 0
Next == n < 3 /\ (\A m \in msgs : PrintT(<<"all", m>>)) /\ msgs' = msgs \cup {n} /\ n' = n + 1
====
