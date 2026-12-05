---- MODULE ProductEmptyFirst ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
\* TLC stops at the empty first factor before it asks the interval its size
Inv == /\ Cardinality({} \X (0..2147483647)) = 0
       /\ Cardinality([{} -> 0..2147483647]) = 1
====
