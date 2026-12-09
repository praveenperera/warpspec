---- MODULE LiveSlots ----
\* 400 * 400 states, over half of the smallest Metal table, so a liveness pass that sized its
\* table from the safety search's load alone would double a fixed --slots
EXTENDS Naturals

VARIABLES x, y

TypeOK == x \in 0..399 /\ y \in 0..399

Init == x = 0 /\ y = 0

Next == \/ x' = (x + 1) % 400 /\ y' = y
        \/ y' = (y + 1) % 400 /\ x' = x

Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)

Starts == <>(x = 0)
====
