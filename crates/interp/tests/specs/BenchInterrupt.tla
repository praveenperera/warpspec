---- MODULE BenchInterrupt ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ Cardinality((1..500000) \cup (500001..1000000)) = 1000000
====
