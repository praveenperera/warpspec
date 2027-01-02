---- MODULE Grows ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == /\ k < 3
        /\ k' = k + 1
        /\ x' = x \cup {i * 37 % 1000 : i \in (k * 40)..(k * 40 + 39)}
Inv == Cardinality(x) < 130
====
