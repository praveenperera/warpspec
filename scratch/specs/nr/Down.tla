---- MODULE Down ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x

Init == x = [i \in 1..2700 |-> 2701 - i]
Next ==
  \E j \in 2698..2700 : x' = [x EXCEPT ![j] = 1]
Inv == Len(x) = 2700
====
