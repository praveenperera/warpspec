---- MODULE QuantUnion ----
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLES x

Init == x = {}
Next == \E s \in ((SUBSET {2}) \cup (SUBSET {1})): x' = s
====
