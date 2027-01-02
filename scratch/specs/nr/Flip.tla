---- MODULE Flip ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..2700 |-> i]
Next ==
  x' = [i \in 1..2700 |-> x[2701 - i]]
Inv == Len(x) = 2700
====
