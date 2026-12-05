---- MODULE MultiStop ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0
Next == x' \in 1..3
Inv == x < 2
Seen == x = 1
Late == x = 3
\* one-worker TLC stops at x = 2, the second of x = 0's successors: 3 generated, 3
\* distinct, 1 queued
====
