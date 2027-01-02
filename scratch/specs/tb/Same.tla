---- MODULE Same ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [i \in 1..90 |-> IF i = 50 THEN 1 ELSE 7]
Next == x[50] < 9 /\ x' = [x EXCEPT ![50] = @ + 1]
Inv == x[1] = 7 /\ x[90] = 7
====
