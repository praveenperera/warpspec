---- MODULE Viol ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..2700 |-> i]
Next ==
  \E j \in 1..3 : x' = [x EXCEPT ![j] = 1]
Inv == x[2] = 2 \/ x[3] = 3
====
