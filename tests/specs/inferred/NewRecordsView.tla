---- MODULE NewRecordsView ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES msgs, n
New == {[a |-> n, b |-> 1]}
Init == msgs = {} /\ n = 0
Next == n < 70 /\ n' = n + 1 /\ msgs' = msgs \cup New
Inv == msgs \cap New = {} /\ Cardinality(msgs) = n /\ Cardinality(msgs \cup New) = n + 1
View == <<msgs, n>>
====
