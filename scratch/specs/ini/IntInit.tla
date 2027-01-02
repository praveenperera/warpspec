---- MODULE IntInit ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE n
Init == n = 100000
Next ==
  n < 100003 /\ n' = n + 1
Inv == n > 0
====
