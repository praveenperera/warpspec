---- MODULE PlusC ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Con == x[2] < 5 /\ x[2047] < 2050 /\ x[2700] < 2702
Init == x = [i \in 1..2700 |-> i]
Next ==
  \E j \in {2, 2047, 2700} : x' = [x EXCEPT ![j] = @ + 1]
Inv == Len(x) = 2700
====
