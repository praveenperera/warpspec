---- MODULE Plus ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..2700 |-> i]
Next ==
  \E j \in {2, 2047, 2700} : x[j] < 2703 /\ x[j] # 5 /\ (j = 2047 => x[j] < 2050) /\ x' = [x EXCEPT ![j] = @ + 1]
Inv == Len(x) = 2700
====
