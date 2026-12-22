---- MODULE Forced ----
\* An action property, which the interpreter checks and the compiled search does not: TLC
\* passes with 4 states generated and 4 distinct
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Rises == [][x' > x]_x
====
