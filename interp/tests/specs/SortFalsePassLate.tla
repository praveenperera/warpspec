---- MODULE SortFalsePassLate ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = "a"
Next == x' = 1 /\ UNCHANGED s
Inv == (x = 0) \/ (\A y \in {x,s} : TRUE)
====
