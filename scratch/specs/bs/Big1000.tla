---- MODULE Big1000 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..1000
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 1000 \in x
====
