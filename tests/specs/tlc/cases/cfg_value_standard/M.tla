---- MODULE M ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == Len(<<x>>) = 1
====
