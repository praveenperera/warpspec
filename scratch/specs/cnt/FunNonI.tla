---- MODULE FunNonI ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality([1..3 -> 3]) + x >= 0
====
