---- MODULE ChooseUnion ----
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLES x

Init == x = CHOOSE s \in ((SUBSET {2}) \cup (SUBSET {1})): s # {}
Next == UNCHANGED x
Inv == x = {2}
====
