---- MODULE UnionLeftLarge ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (Cardinality((1..4000000) \cup (5000000..9000000)) = 8000001) ELSE TRUE
====
