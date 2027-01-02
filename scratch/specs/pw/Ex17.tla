---- MODULE Ex17 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == \E s \in SUBSET (1..17) : Cardinality(s) = x + 1
====
