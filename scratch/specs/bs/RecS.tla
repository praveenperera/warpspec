---- MODULE RecS ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = [a |-> 1..300, b |-> <<1..200, 5>>]
Next ==
  \E j \in 1..2 : \/ x' = [x EXCEPT !.a = @ \ {j}]
    \/ x' = [x EXCEPT !.b[1] = @ \ {j}]
Inv == 9 \in x.a
====
