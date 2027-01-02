---- MODULE FunctionSet ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == \E f \in [1..4 -> 1..9] : f[1] = x + 1
====
