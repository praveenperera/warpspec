---- MODULE X5 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = {{}}
Next == \E s \in x : Cardinality(s) < 9000 /\ x' = {1..(Cardinality(s) * 2 + 1)}
Inv == \A s \in x : Cardinality(s) < 5000
====
