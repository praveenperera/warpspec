---- MODULE StateProductBound ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = (1..4) \X (1..4)
Next == UNCHANGED x
Inv == Cardinality(x)=16
====
