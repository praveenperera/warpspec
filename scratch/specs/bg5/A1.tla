---- MODULE A1 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = {}
Next == \E j \in 1..3 : x' = x \cup {j}
Inv == x \subseteq 1..5000
====
