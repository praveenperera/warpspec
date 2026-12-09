---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
CONSTANT Def
D == TLCGet("diameter")
P == TRUE \/ <>(x = 1)
====
