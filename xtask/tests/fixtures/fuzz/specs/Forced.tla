---- MODULE Forced ----
\* An action property checked by both automatic selection and compiled CPU backends: TLC
\* passes with 4 states generated and 4 distinct
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Rises == [][x' > x]_x
====
