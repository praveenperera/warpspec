---- MODULE ArgOrderMinus ----

EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x /\ (TRUE - Assert(FALSE,"rhs") = 0)
====
