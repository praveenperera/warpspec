---- MODULE SearchSeed ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = (IF TLCGet("config").seed = "42" THEN 1 ELSE 0)
Next == UNCHANGED x
P == x = 0
====
