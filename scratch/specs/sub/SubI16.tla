---- MODULE SubI16 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x \subseteq 1..16
Next == UNCHANGED x
Inv == Cardinality(x) >= 0
====
