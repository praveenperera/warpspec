---- MODULE X6 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 300 /\ x' = {<<i, 0 - i>> : i \in 1..(Cardinality(x) * 2 + 1)}
Inv == \A y \in x : y[1] < 200
====
