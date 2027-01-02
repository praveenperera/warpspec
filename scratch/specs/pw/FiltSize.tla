---- MODULE FiltSize ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == \E F \in {E \in SUBSET (1..21) : Cardinality(E) <= 1} : x + 1 \in F
====
