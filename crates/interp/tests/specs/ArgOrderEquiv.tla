---- MODULE ArgOrderEquiv ----

EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x /\ (1 <=> Assert(FALSE,"rhs"))
====
