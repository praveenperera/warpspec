---- MODULE Bad ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..2700 |-> i]
Next ==
  \E j \in 1..3 : x' = [x EXCEPT ![j] = x[2699 + j]]
Inv == Len(x) = 2700
====
