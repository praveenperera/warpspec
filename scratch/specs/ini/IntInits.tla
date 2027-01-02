---- MODULE IntInits ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE n
Init == n \in {1, 100000}
Next ==
  n % 10 < 5 /\ n' = n + 1
Inv == n > 0
====
