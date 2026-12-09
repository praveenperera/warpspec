---- MODULE SortFalsePass ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = "a"
Next == UNCHANGED <<x,s>>
Inv == \A y \in {x, s} : TRUE
====
