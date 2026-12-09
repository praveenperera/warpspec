---- MODULE DeadlockOverflow ----
\* One initial state deadlocks while the other's successor outgrows the encoding, so the
\* first level both deadlocks and overflows
EXTENDS Naturals

VARIABLE x

Init == x \in {0, 1}

Next == x = 1 /\ x' = x + 1000
====
