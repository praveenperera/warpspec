---- MODULE FiltVarS ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == \A F \in {E \in SUBSET (x..21) : \A e \in E : e <= 3} : Cardinality(F) <= 4
====
