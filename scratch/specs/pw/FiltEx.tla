---- MODULE FiltEx ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == \E F \in {E \in SUBSET (1..21) : \A e \in E : e <= 3} : Cardinality(F) = x + 1
====
