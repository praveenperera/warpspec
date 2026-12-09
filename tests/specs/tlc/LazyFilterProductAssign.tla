---- MODULE LazyFilterProductAssign ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' \in {p \in (1..20) \X (1..20) : p[1] <= 10}
Inv == TRUE
====
