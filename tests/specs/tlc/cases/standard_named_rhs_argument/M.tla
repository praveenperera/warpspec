---- MODULE M ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
F(s) == 0
Apply(G(_), a) == G(a)
Inv == Apply(F, <<x>>) = 0
====
