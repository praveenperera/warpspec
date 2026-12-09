---- MODULE LiveStop ----
\* Its initial state violates StartsHigh, and its next state has no successor: TLC reports
\* the property, not the deadlock
EXTENDS Naturals

VARIABLE x

Init == x = 0

Next == x < 1 /\ x' = x + 1

Spec == Init /\ [][Next]_x

StartsHigh == x >= 1
====
