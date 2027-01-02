---- MODULE s_LazyProduct ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = Head(<<1, x \X 2>>)) \/ UNCHANGED x
====
