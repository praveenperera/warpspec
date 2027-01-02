---- MODULE VBad ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 1..300
Next ==
  \E j \in 1..3 : x' = x \ {j}
Inv == 1 \in x \/ 2 \in x
====
