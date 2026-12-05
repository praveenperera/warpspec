---- MODULE CdotPruned ----
\* a [][A \cdot B]_x property on a step to a state the CONSTRAINT prunes, which TLC tests
\* on the step rather than walking A \cdot B into new successors
EXTENDS Integers
VARIABLE x
Init == x = 0
A == x' = x + 1
B == x' = x + 1
Next == A \cdot B
Good == [][A \cdot B]_x
Bad == [][A]_x
Prune == x = 0
====
