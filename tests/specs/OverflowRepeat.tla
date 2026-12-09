---- MODULE OverflowRepeat ----
\* From x = 0, A builds x = 1 once, Bad divides by zero, and B builds x = 1 three times: TLC
\* writes A's one step before Bad stops it
EXTENDS Naturals

VARIABLE x

Init == x = 0

A == x = 0 /\ x' = 1

Bad == x' = 1 \div x

B == (x = 0 \/ x < 1 \/ x <= 0) /\ x' = 1

Next == A \/ Bad \/ B
====
