---- MODULE s_LazySubset ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = Head(<<1, SUBSET x>>)) \/ UNCHANGED x
====
