---- MODULE LazyFcn ----
\* a function is built only as far as it is applied
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x' = x
F == [i \in 1..2 |-> TLCSet(1, i + x)]
Inv == F[1] /\ TLCGet(1) = 2
====
