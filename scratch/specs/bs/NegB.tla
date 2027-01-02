---- MODULE NegB ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = {0 - 200, 0, 150}
Next ==
  \E j \in {0 - 200, 0 - 3, 150, 99} : x' = (x \ {j}) \cup {0 - j}
Inv == Cardinality(x) < 5
====
