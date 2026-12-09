---- MODULE ConstraintNonBoolCounts ----
EXTENDS Integers
VARIABLE x
Init == x \in 1..3
Next == UNCHANGED x
C == IF x = 1 THEN 1 ELSE TRUE
====
