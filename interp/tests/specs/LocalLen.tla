---- MODULE LocalLen ----
\* Len is Sequences' here: LocalLenHelper's LOCAL Len is its own
EXTENDS Sequences, LocalLenHelper
VARIABLE x
Init == x = Len(<<1>>)
Next == UNCHANGED x
Inv == x = 0
====
