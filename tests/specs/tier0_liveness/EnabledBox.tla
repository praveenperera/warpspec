---- MODULE EnabledBox ----
\* A PROPERTY's []P with an ENABLED in P is of state level, which TLC checks as an invariant
EXTENDS Naturals
VARIABLE x
A == x < 2 /\ x' = x + 1
Init == x = 0
Next == A \/ (x = 2 /\ x' = 3) \/ (x = 3 /\ x' = 3)
CanStep == x # 3 => ENABLED A
Prop == /\ []CanStep
        /\ [][x' >= x]_x
Holds == /\ [](x < 2 => ENABLED A)
         /\ [][x' >= x]_x
====
