---- MODULE M ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
F(s) == 0
Inv == F(<<x>>) = 0
====
