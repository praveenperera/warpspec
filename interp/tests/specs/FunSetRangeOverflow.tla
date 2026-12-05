---- MODULE FunSetRangeOverflow ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ Cardinality([{1} -> 0..2147483647]) > 0
====
