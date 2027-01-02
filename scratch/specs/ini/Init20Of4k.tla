---- MODULE Init20Of4k ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE s
Init == s = {i * 200 : i \in 0..19}
Next ==
  \E j \in 1..3 : s' = s \cup {j}
Inv == Cardinality(s) < 24
====
