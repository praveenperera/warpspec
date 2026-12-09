---- MODULE IntSubsetInt ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Inv == (x = 0) /\ (Int \subseteq Int)
====
