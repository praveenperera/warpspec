---- MODULE A3 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 1..5000
Next == \E j \in 1..3 : x' = x \ {j}
Inv == x \subseteq 1..5000
====
