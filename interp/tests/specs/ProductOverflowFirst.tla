---- MODULE ProductOverflowFirst ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
\* TLC asks each factor whether it is empty in order, failing on the interval before {}
Inv == x = 0 /\ Cardinality((0..2147483647) \X {}) = 0
====
