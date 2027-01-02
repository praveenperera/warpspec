---- MODULE SetInit ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE s, k
Init == s = {<<i, i * 7>> : i \in 1..40} /\ k = 0
Next ==
  k < 3 /\ k' = k + 1 /\ s' = s \cup {<<k, 0 - k>>}
Inv == Cardinality(s) < 50
====
