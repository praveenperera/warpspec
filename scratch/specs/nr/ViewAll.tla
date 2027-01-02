---- MODULE ViewAll ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x, n
Vw == x
Init == x = [i \in 1..2700 |-> i] /\ n = 0
Next ==
  \/ \E j \in 1..3 : x' = [x EXCEPT ![j] = 1] /\ n' = n
  \/ n < 3 /\ n' = n + 1 /\ x' = x
Inv == Len(x) = 2700
====
