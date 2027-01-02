---- MODULE A8 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = {<<i, i>> : i \in 1..3000}
Next == \E j \in 1..3 : x' = x \ {<<j, j>>}
Inv == <<3000, 3000>> \in x
====
