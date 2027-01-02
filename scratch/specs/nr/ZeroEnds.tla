---- MODULE ZeroEnds ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 0..2699 |-> i]
Next ==
  \E j \in {0, 1350, 2699} : x' = [x EXCEPT ![j] = 1]
Inv == x[5] = 5
====
