---- MODULE InSets ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = {1..300}
Next ==
  \E j \in 1..2, s \in x : x' = x \cup {s \ {j}}
Inv == \A s \in x : 9 \in s
====
