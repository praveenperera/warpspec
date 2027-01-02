---- MODULE SubI12 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x \subseteq 1..12
Next == UNCHANGED x
Inv == Cardinality(x) >= 0
====
