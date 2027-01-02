---- MODULE LateOverflow ----
\* A search whose last steps alone leave a compiled integer, a million levels after Init, so
\* it has long shown its counts
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1000000 /\ x' = x + 1 /\ x * 2148 >= 0
====
