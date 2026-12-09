---- MODULE IntervalCardOverLimit ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == Cardinality(1..1000001) = 1000001
====
