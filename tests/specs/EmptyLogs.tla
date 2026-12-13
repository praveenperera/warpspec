---- MODULE EmptyLogs ----
EXTENDS Naturals, Sequences
VARIABLES logs, x
Init == logs = [i \in 1..2 |-> <<>>] /\ x = 0
Next == logs' = logs /\ x' = 1 - x
TypeOK == logs \in [1..2 -> {<<>>}] /\ x \in 0..1
Empty == /\ SubSeq(logs[1], 1, x - x) = <<>>
         /\ SubSeq([i \in 1..Len(logs[2]) |-> i], 1, 0) = <<>>
====
