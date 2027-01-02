---- MODULE Wide4k ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE s, k
Init == s = {} /\ k = 0
Next ==
  k < 3 /\ k' = k + 1 /\ s' = s \cup {i * 37 % 4096 : i \in (k * 40)..(k * 40 + 39)}
Inv == Cardinality(s) < 130
====
