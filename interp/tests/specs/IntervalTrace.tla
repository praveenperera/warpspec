---- MODULE IntervalTrace ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 1..2
Next == x' = 1..3
Inv == Cardinality(x) = 2
====
