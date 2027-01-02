---- MODULE InI16 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x \in SUBSET (1..16)
Next == UNCHANGED x
Inv == Cardinality(x) >= 0
====
