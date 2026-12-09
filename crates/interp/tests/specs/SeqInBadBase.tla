---- MODULE SeqInBadBase ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (<<>> \in Seq(1)) ELSE TRUE
====
