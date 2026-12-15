---- MODULE CardinalityFault ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x \in 0..3
Next == (x = 0 /\ x' = Cardinality(Nat))
     \/ (x = 1 /\ x' = Cardinality(SUBSET Nat))
     \/ (x = 2 /\ x' = Cardinality(UNION {Nat}))
     \/ (x = 3 /\ x' = Cardinality(Nat \cup Nat))
====
