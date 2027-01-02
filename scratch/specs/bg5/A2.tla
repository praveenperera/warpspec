---- MODULE A2 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = {}
Next == \E j \in 1..3 : x' = x \cup {j * 1600}
Inv == x \in SUBSET (1..5000)
====
