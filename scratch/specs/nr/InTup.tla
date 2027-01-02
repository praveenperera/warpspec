---- MODULE InTup ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = <<0, [i \in 1..2700 |-> i]>>
Next ==
  \/ \E j \in 1..3 : x' = [x EXCEPT ![2][j] = 1]
  \/ x[1] < 2 /\ x' = [x EXCEPT ![1] = @ + 1]
Inv == Len(x[2]) = 2700
====
