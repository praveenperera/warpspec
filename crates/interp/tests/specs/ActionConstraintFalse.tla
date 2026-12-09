---- MODULE ActionConstraintFalse ----
VARIABLE x
Init == x = 0
Next == x' = x
C == FALSE
====
