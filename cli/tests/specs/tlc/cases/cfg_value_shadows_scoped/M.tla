---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' = x
R(a) == 5
A(a) == 8
K(a) == a
Inv == Len(<<x>>) = 5
====
