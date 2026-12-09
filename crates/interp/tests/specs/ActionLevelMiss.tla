---- MODULE ActionLevelMiss ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 2 ELSE x
Safe == [][x' = TLCGet("level")]_x
====
