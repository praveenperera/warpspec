---- MODULE ToStringInterval ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (ToString(1..3) = "1..3") ELSE TRUE
====
