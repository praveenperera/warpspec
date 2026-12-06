---- MODULE CdotRest ----
\* \cdot followed by more conjuncts, its second action reading the first's state
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' = x + 1
B == x < 3 /\ x' = 2 * x
Next == (A \cdot B) /\ y' = y + x
====
