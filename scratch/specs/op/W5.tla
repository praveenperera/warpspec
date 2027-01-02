---- MODULE W5 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {{}}
Next == \E s \in x : Cardinality(s) < 300 /\ x' = {1..(Cardinality(s) * 2 + 1)}
Inv == \A s \in x : Cardinality(s) < 200
====
