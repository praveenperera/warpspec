---- MODULE OneBig ----
\* One state holding a function of a million entries. TLC: 1 distinct state, 2 generated,
\* depth 1, none queued
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [i \in 1..1000000 |-> i]
Next == UNCHANGED x
Inv == Len(x) = 1000000
====
