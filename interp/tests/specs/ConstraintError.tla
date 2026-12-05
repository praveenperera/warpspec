---- MODULE ConstraintError ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Con == IF x = 0 THEN TRUE ELSE x \div 0 = 0
====
