---- MODULE Sets ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..600 |-> {i, i + 40}]
Next ==
  \E j \in 1..3 : x' = [x EXCEPT ![j] = @ \cup {1}]
Inv == Cardinality(x[9]) = 2
====
