---- MODULE FuncSetBadRange ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (Cardinality([{} -> 7]) = 1) ELSE TRUE
====
