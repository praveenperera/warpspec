---- MODULE A9 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = {1..5000}
Next == \E j \in 1..3 : x' = x \cup {1..j}
Inv == 1..5000 \in x
====
