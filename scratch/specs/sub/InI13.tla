---- MODULE InI13 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x \in SUBSET (1..13)
Next == UNCHANGED x
Inv == Cardinality(x) >= 0
====
