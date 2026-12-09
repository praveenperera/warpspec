---- MODULE UnionLimitOutput ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (Cardinality((1..500001) \cup (500002..1000001)) = 1000001) ELSE TRUE
====
