---- MODULE LocalLenInst ----
\* a bare INSTANCE brings LocalLenHelper's HelperLen, never its LOCAL Len
EXTENDS Naturals, Sequences
INSTANCE LocalLenHelper
VARIABLE x
Init == x = Len(<<1>>) + HelperLen
Next == UNCHANGED x
Inv == x = 0
====
