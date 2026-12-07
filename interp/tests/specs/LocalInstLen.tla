---- MODULE LocalInstLen ----
\* LocalInstLenHelper's LOCAL INSTANCE LocalLenDef is its own
EXTENDS Sequences, LocalInstLenHelper
VARIABLE x
Init == x = Len(<<1>>)
Next == UNCHANGED x
Inv == x = 0
====
