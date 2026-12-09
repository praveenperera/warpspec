---- MODULE LazyFalsePass ----
\* TLC applies F lazily, so only F[1]'s TLCSet runs, and Inv is violated
EXTENDS Naturals, TLC
VARIABLE x
Id(f) == f
F == [i \in {1, 2} |-> TLCSet(0, i) /\ x = x]
Init == x = 0
Next == UNCHANGED x
Inv == TLCSet(0, 0) /\ Id(F)[1] /\ TLCGet(0) = 2
====
