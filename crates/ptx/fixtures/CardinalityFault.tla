---- MODULE CardinalityFault ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x \in 0..1
Next == (x = 0 /\ x' = Cardinality(Nat))
     \/ (x = 1 /\ x' = Cardinality(SUBSET Nat))
====
