---- MODULE Countdown ----
\* Counts down from N and stops at 0, which TLC reports as a deadlock
EXTENDS Naturals

CONSTANT N

VARIABLE x

TypeOK == x \in 0..N

Init == x = N

Next == x > 0 /\ x' = x - 1

\* a VIEW keeping only the parity, so the countdown stops once a parity repeats
Parity == x % 2

Spec == Init /\ [][Next]_x

Done == <>(x = 0)
====
