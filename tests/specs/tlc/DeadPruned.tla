---- MODULE DeadPruned ----
\* Every successor of the initial state is pruned by the CONSTRAINT, and fails the action
\* property: TLC's simulator reports the property, not a deadlock
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Keep == x = 0
Still == [][x' = x]_x
Spec == Init /\ [][Next]_x
====
