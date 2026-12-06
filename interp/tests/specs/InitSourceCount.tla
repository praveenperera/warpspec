---- MODULE InitSourceCount ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE x
Init == x \in 0..2
Inv == IF x = 0 THEN 1 ELSE TRUE
Next == UNCHANGED x
====
