---- MODULE Dyn1000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 1000 /\ x' = x + 1
Inv == Len([i \in 1..x |-> i * x]) = x
====
