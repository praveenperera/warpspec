---- MODULE B4097 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..4097
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 4097 \in x
====
