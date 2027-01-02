---- MODULE SetGrow ----
EXTENDS Integers, Sequences
VARIABLES s, n
Init == s = {} /\ n = 0
Next == n < 40 /\ n' = n + 1 /\ s' = s \cup {n * n}
Inv == n < 100
====
