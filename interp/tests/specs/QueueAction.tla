---- MODULE QueueAction ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == x' \in 0..2
Spec == Init /\ [][Next]_x
P == [][x' < 2]_x
====
