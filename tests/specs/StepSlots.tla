---- MODULE StepSlots ----
\* Three states, more than two slots hold; the liveness pass, which checks these PROPERTIES,
\* takes no --slots, so the plain search's full table must not stop the run in its place
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
StepOK == [][x' < 2]_x
StepFine == [][x' < 3]_x
====
