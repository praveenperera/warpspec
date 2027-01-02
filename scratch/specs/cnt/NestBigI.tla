---- MODULE NestBigI ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Cardinality((1..5000000) \X {1, 2}) + x >= 0
====
