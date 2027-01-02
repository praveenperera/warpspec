---- MODULE s_LazyRecSet ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = Head(<<1, [a : x]>>)) \/ UNCHANGED x
====
