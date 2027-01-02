---- MODULE P3 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 100 /\ x' = x \cup {Cardinality(x) + 1}
Inv == x \subseteq 1..100000
====
