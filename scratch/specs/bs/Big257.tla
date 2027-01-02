---- MODULE Big257 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..257
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 257 \in x
====
