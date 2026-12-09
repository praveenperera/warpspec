---- MODULE WideViol ----
\* Init's state has five successors, each breaking Inv. A level table of four slots keeps four
\* of them and fills on the fifth, and TLC, with no such table, reports Inv at depth 1; so must
\* a search whose table filled, on the successors it kept
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..5
Init == x = 0
Next == x' \in 1..5
Inv == x = 0
====
