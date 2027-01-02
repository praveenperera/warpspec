---- MODULE A7 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = [a |-> {i * 2 : i \in 1..5000}, b |-> 0]
Next == \E j \in 1..3 : x' = [x EXCEPT !.a = @ \ {2 * j}]
Inv == 10000 \in x.a
====
