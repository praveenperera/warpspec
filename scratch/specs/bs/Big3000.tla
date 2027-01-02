---- MODULE Big3000 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..3000
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 3000 \in x
====
