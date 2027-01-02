---- MODULE B60 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..60
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 60 \in x
====
