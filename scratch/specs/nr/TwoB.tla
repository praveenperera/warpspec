---- MODULE TwoB ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..60, j \in 1..45 |-> i * j]
Next ==
  \E j \in 1..3 : x' = [x EXCEPT ![j, 1] = 1]
Inv == x[4, 4] = 16
====
