---- MODULE B4000 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..4000
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 4000 \in x
====
