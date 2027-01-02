---- MODULE CardFunBig ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality([1..7 -> 1..10]) > x
====
