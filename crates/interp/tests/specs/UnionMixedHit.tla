---- MODULE UnionMixedHit ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (1 \in ({1} \cup {TRUE})) ELSE TRUE
====
