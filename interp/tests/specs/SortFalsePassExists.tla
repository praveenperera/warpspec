---- MODULE SortFalsePassExists ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = "a"
Next == UNCHANGED <<x,s>>
Inv == \E y \in {x, s} : x = 0
====
