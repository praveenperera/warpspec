---- MODULE InI12 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x \in SUBSET (1..12)
Next == UNCHANGED x
Inv == Cardinality(x) >= 0
====
