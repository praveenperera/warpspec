---- MODULE InRec ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [a |-> [i \in 1..2700 |-> i], b |-> 0]
Next ==
  \/ \E j \in 1..3 : x' = [x EXCEPT !.a[j] = 1]
  \/ x.b < 2 /\ x' = [x EXCEPT !.b = @ + 1]
Inv == Len(x.a) = 2700
====
