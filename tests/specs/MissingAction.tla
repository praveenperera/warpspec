---- MODULE MissingAction ----
\* Unused can never be taken, so the generated model has no slot for it; TLC's coverage
\* lists it at 0:0, and so does warpspec's
EXTENDS Naturals
VARIABLE x
Init == x = 0
Stay == UNCHANGED x
Unused == FALSE /\ x' = 1
Next == Stay \/ Unused
====
