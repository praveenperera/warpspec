---- MODULE StepSlots ----
\* Three states, more than two slots hold. A search that checks a step PROPERTY is not bounded
\* by --slots, so the full table must not stop it, and one that checks only InRange is
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
StepOK == [][x' < 2]_x
InRange == x < 3
StepFine == [][x' < 3]_x
====
