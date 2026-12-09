---- MODULE NextInUnion ----
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLES x

Init == x = {}
Next == x' \in ((SUBSET {2}) \cup (SUBSET {1}))
====
