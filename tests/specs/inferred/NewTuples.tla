---- MODULE NewTuples ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES msgs, n
New == {<<n, "m">>, <<n, "k">>}
Init == msgs = {} /\ n = 0
Next == n < 20 /\ n' = n + 1 /\ msgs' = msgs \cup New
Inv == (msgs \ New) = msgs /\ Cardinality(msgs \cup New) = 2 * n + 2
====
