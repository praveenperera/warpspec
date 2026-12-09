---- MODULE SpecIdNum ----
\* Id(3) is an initial predicate that is not a Boolean (exit 75)
EXTENDS Naturals
VARIABLE x
Id(b) == b
Spec == (x = 0) /\ [][x' = x]_x /\ Id(3)
====
