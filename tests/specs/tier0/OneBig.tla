---- MODULE OneBig ----
\* One state holding a function of 2.5 million entries. TLC: 1 distinct state, 2 generated,
\* depth 1, none queued
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [i \in 1..2500000 |-> i]
Next == UNCHANGED x
Inv == Len(x) = 2500000
====
