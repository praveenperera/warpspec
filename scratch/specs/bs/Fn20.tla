---- MODULE Fn20 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = [k \in 1..20 |-> 1..300]
Next ==
  \E j \in 1..2, k \in {1, 20} : x' = [x EXCEPT ![k] = @ \ {j}]
Inv == \A k \in 1..20 : 9 \in x[k]
====
