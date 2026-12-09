---- MODULE ConstraintFlag ----
VARIABLE x
Init == x = 0
Next == x' = 1
Con == IF x = 0 THEN TRUE ELSE 1
====
