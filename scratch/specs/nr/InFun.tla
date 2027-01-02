---- MODULE InFun ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [k \in 1..3 |-> [i \in 1..900 |-> i]]
Next ==
  \E j \in 1..2, k \in 1..3 : x' = [x EXCEPT ![k][j] = 1]
Inv == Len(x[2]) = 900
====
