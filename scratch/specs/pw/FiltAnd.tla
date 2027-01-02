---- MODULE FiltAnd ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality({E \in SUBSET (1..21) : (\A e \in E : e % 2 = 0) /\ \A f \in E : f < 7 + x}) >= 8
====
