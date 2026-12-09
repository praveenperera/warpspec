---- MODULE SortDisagrees ----
EXTENDS Naturals
VARIABLES x, s

Init == x = 0 /\ s = "a"
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED s
\* TLC sorts {x, s} to enumerate it and stops comparing 0 with "a" (exit 75)
Inv == \A y \in {x, s} : FALSE
====
