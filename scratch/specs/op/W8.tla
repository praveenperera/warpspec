---- MODULE W8 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 300 /\ x' = 1..(Cardinality(x) * 2 + 1)
Inv == TRUE
V == Cardinality(x) % 4
====
