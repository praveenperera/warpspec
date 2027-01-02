---- MODULE SetPairs ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = (1..60) \X (1..60)
Next ==
  \E j \in 1..3 : x' = x \ {<<j, j>>}
Inv == <<9, 9>> \in x
====
