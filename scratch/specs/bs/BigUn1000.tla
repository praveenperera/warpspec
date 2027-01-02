---- MODULE BigUn1000 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = {1}
Next ==
  \E j \in 1..3 : x' = x \cup {j, 1000 + j}
Inv == 1 \in x
====
