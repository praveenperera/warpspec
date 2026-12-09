---- MODULE ActionConstraintLevel ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 2
Allow == TLCGet("level") = 1
Safe == x < 2
====
