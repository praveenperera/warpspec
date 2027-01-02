---- MODULE Big4096 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..4096
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 4096 \in x
====
