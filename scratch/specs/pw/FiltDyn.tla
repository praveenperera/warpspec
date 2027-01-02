---- MODULE FiltDyn ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == {E \in SUBSET (1..21) : \A e \in E : e > 18 + x} # {{x}}
====
