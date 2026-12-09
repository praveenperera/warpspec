---- MODULE RepeatBad ----
\* Next generates the state that violates Inv three times, once per true disjunct
EXTENDS Naturals

VARIABLE x

Init == x = 0

Next == (x = 0 \/ x < 1 \/ x <= 0) /\ x' = 1

Inv == x = 0
====
