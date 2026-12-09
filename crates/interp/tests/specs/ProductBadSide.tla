---- MODULE ProductBadSide ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (Cardinality({} \X 7) = 0) ELSE TRUE
====
