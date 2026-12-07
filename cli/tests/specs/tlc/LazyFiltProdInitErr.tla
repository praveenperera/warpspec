---- MODULE LazyFiltProdInitErr ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = 0 /\ <<1, "a">> \notin {p \in (1..2) \X (1..2) : p[1] = 2}
Next == UNCHANGED x
Inv == TRUE
====
