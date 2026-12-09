---- MODULE SimWorkers ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet("config").traces
Next == UNCHANGED x
Inv == x = 1
\* TLC reports -simulate num times the workers, so with -workers 2 and num=1 Init is x = 2
====
