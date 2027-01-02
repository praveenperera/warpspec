---- MODULE Strs ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..2700 |-> IF i % 2 = 0 THEN i ELSE 0]
Next ==
  \E j \in 1..4 : x' = [x EXCEPT ![j] = 7]
Inv == Len(x) = 2700
====
