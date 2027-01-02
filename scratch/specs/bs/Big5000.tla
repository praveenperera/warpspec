---- MODULE Big5000 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..5000
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 5000 \in x
====
