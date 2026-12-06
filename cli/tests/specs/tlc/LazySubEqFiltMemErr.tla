---- MODULE LazySubEqFiltMemErr ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = {}
Next == x' \subseteq {1, 2} /\ <<1, "a">> \notin {p \in (1..2) \X (1..2) : p[1] = 2}
Inv == TRUE
====
