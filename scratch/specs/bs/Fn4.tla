---- MODULE Fn4 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = [k \in 1..4 |-> 1..900]
Next ==
  \E j \in 1..2, k \in 1..4 : x' = [x EXCEPT ![k] = @ \ {j}]
Inv == \A k \in 1..4 : 9 \in x[k]
====
