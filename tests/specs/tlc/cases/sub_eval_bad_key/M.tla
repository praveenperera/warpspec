---- MODULE M ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Sub == TLCGet("wrong")

====
