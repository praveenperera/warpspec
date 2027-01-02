---- MODULE SubI13 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x \subseteq 1..13
Next == UNCHANGED x
Inv == Cardinality(x) >= 0
====
