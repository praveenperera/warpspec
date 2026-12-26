---- MODULE HostSwapRecord ----
VARIABLE f
Init == f = [a |-> 0, c |-> 1]
Next == f' = [a |-> f.c, c |-> f.a]
====
