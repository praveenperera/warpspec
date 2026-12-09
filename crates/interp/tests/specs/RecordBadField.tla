---- MODULE RecordBadField ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (Cardinality([a : {}, b : 7]) = 0) ELSE TRUE
====
