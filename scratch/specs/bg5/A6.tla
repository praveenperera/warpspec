---- MODULE A6 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = [i \in 1..2 |-> 1..5000]
Next == \E j \in 1..2 : x' = [x EXCEPT ![j] = @ \ {j}]
Inv == 5000 \in x[1]
====
