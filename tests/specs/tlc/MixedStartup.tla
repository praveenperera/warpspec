---- MODULE MixedStartup ----
\* Written in this order TLC compares 1 with "s" before it finds 1, and stops
EXTENDS Naturals
ASSUME 1 \in {"s", 1}
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
