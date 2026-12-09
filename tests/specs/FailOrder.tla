---- MODULE FailOrder ----
\* From x = 0, A steps to 1, then Bad and Worse both divide by zero, then B steps to 2: TLC
\* writes A's step and stops at Bad, and no CONSTRAINT prunes anything
EXTENDS Naturals

VARIABLE x

Init == x = 0

A == x' = 1

Bad == x' = 1 \div x

Worse == x' = 2 \div x

B == x' = 2

Next == A \/ Bad \/ Worse \/ B
====
