---- MODULE FiniteViewLevelAC ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x' = x
V == <<x, IF TLCGet("level") < 3 THEN TLCGet("level") ELSE 3>>
AC == x' = x

====
