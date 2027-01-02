---- MODULE NewRecordsSwap ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES msgs, n
New == {[a |-> n, b |-> 1]}
Init == msgs = {} /\ n = 0
Next == n < 70 /\ n' = n + 1 /\ msgs' = New \cup msgs
Inv == msgs \cap New = {} /\ Cardinality(msgs) = n /\ Cardinality(New \cup msgs) = n + 1
====
